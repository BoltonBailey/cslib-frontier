#!/usr/bin/env python3
"""Differential test suite comparing formalized `Cslib.SQL` (`sql_eval`) against SQLite.

Generates a curated adversarial edge-case corpus plus seeded random schemas, bag tables and
type-correct queries covering all constructors of `Cslib.SQL.Expr` and `Cslib.SQL.Query`, runs each
query through both `sql_eval --simplify --join-size` (compiled from `scripts/SqlEval.lean`) and
Python's stdlib `sqlite3` (`:memory:`), and checks exact order-independent bag (multiset) equality
with `NULL` and column-type agreement across:

1. `Cslib.SQL.Query.eval D q` (raw formalized evaluation),
2. `Cslib.SQL.Query.eval D q.simplify` (formalized proof-producing simplifier),
3. SQLite execution of the translated raw query, and
4. SQLite execution of the translated simplified query AST,

plus every equijoin cardinality reported via `Cslib.Streaming.joinSize` and targeted specification-
boundary checks where `Cslib.SQL` intentionally differs from SQLite:

* **Booleans**: `Cslib.SQL` has a distinct `SqlType.bool`; SQLite represents `TRUE`/`FALSE` as
  integers `1`/`0` (decoded back using each result column's verified static `SqlType`).
* **Static typing vs. type affinity**: `Cslib.SQL` rejects cross-type comparisons (`1 = '1'`),
  non-boolean filters (`WHERE 1`) and mixed-type `UNION ALL`, whereas SQLite coerces dynamically.
* **Division and remainder by zero**: `Cslib.SQL` fails strictly with `EvalError.divisionByZero` on
  a non-null dividend (`1 / 0`), while SQLite returns `NULL`. Both return `NULL` on `NULL / 0`, and
  both truncate integer `/` toward zero with dividend-signed `%` (`-7 / 2 = -3`, `-7 % 2 = -1`).
* **Integer width**: `Cslib.SQL` uses unbounded integers (`Int`), while SQLite `INTEGER` is signed
  64-bit two's complement and promotes overflow to IEEE-754 `REAL`. Random integer expressions keep
  intermediate values well within signed 64-bit range; a boundary test checks unbounded `Int` in
  `sql_eval`.
* **Zero-column projections**: `Cslib.SQL.Query.project ![] q` produces 0-column rows preserving bag
  multiplicity, whereas SQLite syntax requires at least one `SELECT` column; zero-column cases are
  checked directly against `sql_eval` and `Query.simplify`.

Usage:
    lake build sql_eval
    python3 -B scripts/diff_test_sql.py --cases 300 --seed 42
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, field
import json
from pathlib import Path
import random
import re
import sqlite3
import subprocess
import sys
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SQL_EVAL = ROOT / ".lake/build/bin/sql_eval"

SqlType = str  # "int" | "text" | "bool"
# Canonical tagged cell so Python `True == 1` and `False == 0` never collide in `Counter` keys.
TaggedCell = tuple[str, int | str | bool | None]
TaggedRow = tuple[TaggedCell, ...]
Bag = Counter[TaggedRow]

SQL_TYPES: tuple[SqlType, ...] = ("int", "text", "bool")
ARITH_DIV: tuple[str, ...] = ("div", "mod")
CMP_OPS: tuple[str, ...] = ("eq", "ne", "lt", "le", "gt", "ge")
DECIMAL_INT_RE = re.compile(r"-?[0-9]+\Z")

CMP_SQL: dict[str, str] = {
    "eq": "=",
    "ne": "<>",
    "lt": "<",
    "le": "<=",
    "gt": ">",
    "ge": ">=",
}
ARITH_SQL: dict[str, str] = {
    "add": "+",
    "sub": "-",
    "mul": "*",
    "div": "/",
    "mod": "%",
}

TEXT_POOL: tuple[str, ...] = (
    "",
    "a",
    "b",
    "A",
    "B",
    "ab",
    "ba",
    "0",
    "1",
    "01",
    "2",
    "10",
    "-1",
    " ",
    "a'b",
    "x''y",
    "null",
    "TRUE",
    "café",
    "λ",
)
INT_POOL: tuple[int, ...] = (-17, -7, -3, -2, -1, 0, 1, 2, 3, 5, 7, 12, 42)
_UNSET = object()


@dataclass(frozen=True)
class DiffCase:
    """One differential test case over a typed database schema."""

    name: str
    category: str
    spec: dict[str, Any]


@dataclass(frozen=True)
class BoundaryCase:
    """One standalone `expr`, static-typing, schema or model-boundary check on `sql_eval`."""

    name: str
    spec: dict[str, Any]
    expect_code: int
    expect_status: str
    expect_error: str | None = None
    expect_row_count: int | None = None
    expect_value: Any = _UNSET
    sqlite_sql: str | None = None
    expect_sqlite_rows: list[tuple[Any, ...]] | None = None
    allow_ill_typed: bool = False


# --- Tagged canonical bag representation ---------------------------------------------------------


def tag_json_cell(cell: Any, col_type: SqlType) -> TaggedCell:
    """Decode a JSON datum emitted by `sql_eval` into a strictly type-tagged tuple."""
    if cell is None:
        return ("null", None)
    if col_type == "bool":
        if not isinstance(cell, bool):
            raise ValueError(f"expected JSON bool for bool column, got {cell!r}")
        return ("bool", cell)
    if col_type == "int":
        if isinstance(cell, bool) or not isinstance(cell, int):
            raise ValueError(f"expected JSON int for int column, got {cell!r}")
        return ("int", cell)
    if col_type == "text":
        if not isinstance(cell, str):
            raise ValueError(f"expected JSON str for text column, got {cell!r}")
        return ("text", cell)
    raise ValueError(f"unknown SQL type {col_type!r}")


def tag_sqlite_cell(cell: Any, col_type: SqlType) -> TaggedCell:
    """Decode a SQLite result cell under the column's static `Cslib.SQL` type."""
    if cell is None:
        return ("null", None)
    if col_type == "bool":
        if isinstance(cell, bool) or not isinstance(cell, int) or cell not in (0, 1):
            raise ValueError(f"expected SQLite 0/1 for bool column, got {cell!r} ({type(cell)})")
        return ("bool", bool(cell))
    if col_type == "int":
        # Reject `float` too: SQLite promotes 64-bit integer overflow to REAL.
        if isinstance(cell, bool) or not isinstance(cell, int):
            raise ValueError(f"expected SQLite int for int column, got {cell!r} ({type(cell)})")
        return ("int", cell)
    if col_type == "text":
        if not isinstance(cell, str):
            raise ValueError(f"expected SQLite str for text column, got {cell!r} ({type(cell)})")
        return ("text", cell)
    raise ValueError(f"unknown SQL type {col_type!r}")


def bag_from_json_rows(rows: list[list[Any]], col_types: list[SqlType]) -> Bag:
    bag: Bag = Counter()
    for row in rows:
        if len(row) != len(col_types):
            raise ValueError(f"row length {len(row)} != schema length {len(col_types)}")
        bag[tuple(tag_json_cell(c, t) for c, t in zip(row, col_types))] += 1
    return bag


def bag_from_json_bag_field(entries: list[dict[str, Any]], col_types: list[SqlType]) -> Bag:
    bag: Bag = Counter()
    for entry in entries:
        tagged = tuple(tag_json_cell(c, t) for c, t in zip(entry["row"], col_types))
        if tagged in bag:
            raise ValueError(f"duplicate row entry in sql_eval `bag` output: {tagged!r}")
        count = entry["count"]
        if not isinstance(count, int) or count <= 0:
            raise ValueError(f"invalid bag multiplicity {count!r}")
        bag[tagged] = count
    return bag


def bag_from_sqlite_rows(rows: list[tuple[Any, ...]], col_types: list[SqlType]) -> Bag:
    bag: Bag = Counter()
    for row in rows:
        if len(row) != len(col_types):
            raise ValueError(f"SQLite row length {len(row)} != schema length {len(col_types)}")
        bag[tuple(tag_sqlite_cell(c, t) for c, t in zip(row, col_types))] += 1
    return bag


# --- Translation of canonical `Cslib.SQL` JSON ASTs to SQLite SQL --------------------------------


def quote_ident(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


def quote_sql_string(value: str) -> str:
    if "\x00" in value:
        raise ValueError("NUL bytes are excluded from SQLite string literal translation")
    return "'" + value.replace("'", "''") + "'"


def _parse_tagged_int(datum: dict[str, Any]) -> int:
    if set(datum) != {"int"} or not isinstance(datum["int"], str):
        raise ValueError(f"expected {{'int': '<decimal>'}}, got {datum!r}")
    if not DECIMAL_INT_RE.fullmatch(datum["int"]):
        raise ValueError(f"invalid decimal integer string {datum['int']!r}")
    return int(datum["int"])


def _int_to_sql(z: int) -> str:
    if not (-(1 << 63) <= z < (1 << 63)):
        raise ValueError(f"integer {z} outside SQLite signed 64-bit range")
    # In SQLite `-9223372036854775808` parses as REAL unless constructed with arithmetic.
    if z == -(1 << 63):
        return "(-9223372036854775807 - 1)"
    return f"({z})" if z < 0 else str(z)


def datum_to_sql(datum: Any) -> str:
    """Translate a canonical JSON `Cslib.SQL.Datum` to a SQLite literal preserving type."""
    if datum is None:
        return "NULL"
    if isinstance(datum, dict):
        return _int_to_sql(_parse_tagged_int(datum))
    if isinstance(datum, bool):
        return "1" if datum else "0"
    if isinstance(datum, int):
        return _int_to_sql(datum)
    if isinstance(datum, str):
        return quote_sql_string(datum)
    raise ValueError(f"unsupported datum {datum!r}")


def _exact_nat(value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"expected non-negative int, got {value!r}")
    return value


def resolve_column_py(cols: list[dict[str, Any]], qualifier: str | None, name: str) -> int:
    """Mirror `Cslib.SQL.resolveColumn` for translating `col_name` references to positional SQL."""
    matches = [
        idx
        for idx, col in enumerate(cols)
        if col["name"] == name and (qualifier is None or col.get("qualifier") == qualifier)
    ]
    if not matches:
        raise ValueError(f"unknownColumn: {qualifier + '.' if qualifier else ''}{name}")
    if len(matches) > 1:
        raise ValueError(f"ambiguousColumn: {qualifier + '.' if qualifier else ''}{name}")
    return matches[0]


def expr_to_sql(expr: dict[str, Any], col_refs: list[str], cols_meta: list[dict[str, Any]]) -> str:
    """Translate a canonical JSON `Cslib.SQL.Expr` node to a parenthesized SQLite expression."""
    op = expr["op"]
    if op == "lit":
        if expr["value"] is None:
            raise ValueError("`lit` value cannot be null")
        return datum_to_sql(expr["value"])
    if op == "null":
        if expr["type"] not in SQL_TYPES:
            raise ValueError(f"unknown SQL type {expr['type']!r}")
        return "NULL"
    if op == "col":
        return col_refs[_exact_nat(expr["index"])]
    if op == "col_name":
        idx = resolve_column_py(cols_meta, expr.get("qualifier"), expr["name"])
        return col_refs[idx]
    if op == "unary":
        unop = expr["unop"]
        arg_sql = expr_to_sql(expr["arg"], col_refs, cols_meta)
        if unop == "not":
            return f"(NOT ({arg_sql}))"
        if unop == "neg":
            # Keep whitespace after `-` so nested negations never form a SQL `--` comment.
            return f"(- ({arg_sql}))"
        if unop == "is_null":
            return f"(({arg_sql}) IS NULL)"
        if unop == "is_not_null":
            return f"(({arg_sql}) IS NOT NULL)"
        raise ValueError(f"unknown unary op {unop!r}")
    if op == "binary":
        binop = expr["binop"]
        lhs = expr_to_sql(expr["left"], col_refs, cols_meta)
        rhs = expr_to_sql(expr["right"], col_refs, cols_meta)
        if binop in ARITH_SQL:
            return f"(({lhs}) {ARITH_SQL[binop]} ({rhs}))"
        if binop in CMP_SQL:
            return f"(({lhs}) {CMP_SQL[binop]} ({rhs}))"
        if binop == "and":
            return f"(({lhs}) AND ({rhs}))"
        if binop == "or":
            return f"(({lhs}) OR ({rhs}))"
        if binop == "concat":
            return f"(({lhs}) || ({rhs}))"
        raise ValueError(f"unknown binary op {binop!r}")
    if op == "in":
        arg_sql = expr_to_sql(expr["arg"], col_refs, cols_meta)
        items = ", ".join(datum_to_sql(v) for v in expr["list"])
        return f"(({arg_sql}) IN ({items}))"
    if op == "case":
        w = expr_to_sql(expr["when"], col_refs, cols_meta)
        t = expr_to_sql(expr["then"], col_refs, cols_meta)
        e = expr_to_sql(expr["else"], col_refs, cols_meta)
        return f"(CASE WHEN ({w}) THEN ({t}) ELSE ({e}) END)"
    raise ValueError(f"unknown expression op {op!r}")


class _AliasCounter:
    def __init__(self) -> None:
        self._n = 0

    def fresh(self, prefix: str = "q") -> str:
        self._n += 1
        return f"{prefix}_{self._n}"


def query_to_sql(
    query: dict[str, Any],
    tables_by_name: dict[str, dict[str, Any]],
    aliases: _AliasCounter | None = None,
) -> tuple[str, list[dict[str, Any]]]:
    """Translate a canonical `Cslib.SQL.Query` JSON AST to a SQLite `SELECT` whose output columns
    are named `"c0", ..., "c{k-1}"`, returning `(sql, columns_metadata)`."""
    if aliases is None:
        aliases = _AliasCounter()
    op = query["op"]

    if op == "table":
        tbl = tables_by_name[query["name"]]
        cols = list(tbl["columns"])
        if not cols:
            raise ValueError("SQLite does not support zero-column tables")
        t_alias = aliases.fresh("t")
        proj = ", ".join(
            f"{quote_ident(t_alias)}.{quote_ident(f'c{i}')} AS {quote_ident(f'c{i}')}"
            for i in range(len(cols))
        )
        sql = f"SELECT {proj} FROM {quote_ident('tbl_' + tbl['name'])} AS {quote_ident(t_alias)}"
        return sql, cols

    if op == "select":
        sub_sql, cols = query_to_sql(query["from"], tables_by_name, aliases)
        s_alias = aliases.fresh("s")
        refs = [f"{quote_ident(s_alias)}.{quote_ident(f'c{i}')}" for i in range(len(cols))]
        pred_sql = expr_to_sql(query["where"], refs, cols)
        proj = ", ".join(f"{r} AS {quote_ident(f'c{i}')}" for i, r in enumerate(refs))
        return f"SELECT {proj} FROM ({sub_sql}) AS {quote_ident(s_alias)} WHERE {pred_sql}", cols

    if op == "project":
        sub_sql, in_cols = query_to_sql(query["from"], tables_by_name, aliases)
        raw_exprs = query["exprs"]
        if not raw_exprs:
            raise ValueError("SQLite does not support zero-column SELECT lists")
        p_alias = aliases.fresh("p")
        refs = [f"{quote_ident(p_alias)}.{quote_ident(f'c{i}')}" for i in range(len(in_cols))]
        select_items: list[str] = []
        out_cols: list[dict[str, Any]] = []
        for idx, item in enumerate(raw_exprs):
            if "expr" in item:
                e_node = item["expr"]
                alias_name = item["alias"]
                if not isinstance(alias_name, str):
                    raise ValueError(f"expected string alias, got {alias_name!r}")
                qual = item.get("qualifier")
            else:
                e_node = item
                alias_name = None
                qual = None
            e_sql = expr_to_sql(e_node, refs, in_cols)
            select_items.append(f"{e_sql} AS {quote_ident(f'c{idx}')}")
            base = _base_col_for_expr(e_node, in_cols, idx)
            out_cols.append({
                "name": alias_name if alias_name is not None else base["name"],
                "qualifier": qual if alias_name is not None else base.get("qualifier"),
                "type": base["type"],
            })
        proj = ", ".join(select_items)
        return f"SELECT {proj} FROM ({sub_sql}) AS {quote_ident(p_alias)}", out_cols

    if op == "join":
        if "eq_cols" in query and "on" in query:
            raise ValueError("join node cannot specify both `eq_cols` and `on`")
        left_sql, l_cols = query_to_sql(query["left"], tables_by_name, aliases)
        right_sql, r_cols = query_to_sql(query["right"], tables_by_name, aliases)
        l_alias = aliases.fresh("l")
        r_alias = aliases.fresh("r")
        l_refs = [f"{quote_ident(l_alias)}.{quote_ident(f'c{i}')}" for i in range(len(l_cols))]
        r_refs = [f"{quote_ident(r_alias)}.{quote_ident(f'c{j}')}" for j in range(len(r_cols))]
        all_refs = l_refs + r_refs
        all_cols = l_cols + r_cols
        if "eq_cols" in query:
            li, rj = query["eq_cols"]
            on_sql = f"(({l_refs[_exact_nat(li)]}) = ({r_refs[_exact_nat(rj)]}))"
        elif "on" in query:
            on_sql = expr_to_sql(query["on"], all_refs, all_cols)
        else:
            on_sql = "1"
        proj = ", ".join(f"{ref} AS {quote_ident(f'c{k}')}" for k, ref in enumerate(all_refs))
        sql = (
            f"SELECT {proj} FROM ({left_sql}) AS {quote_ident(l_alias)} "
            f"INNER JOIN ({right_sql}) AS {quote_ident(r_alias)} ON {on_sql}"
        )
        return sql, all_cols

    if op == "union_all":
        left_sql, l_cols = query_to_sql(query["left"], tables_by_name, aliases)
        right_sql, r_cols = query_to_sql(query["right"], tables_by_name, aliases)
        if len(l_cols) != len(r_cols):
            raise ValueError("union_all arity mismatch")
        la = aliases.fresh("ul")
        ra = aliases.fresh("ur")
        lp = ", ".join(
            f"{quote_ident(la)}.{quote_ident(f'c{i}')} AS {quote_ident(f'c{i}')}"
            for i in range(len(l_cols))
        )
        rp = ", ".join(
            f"{quote_ident(ra)}.{quote_ident(f'c{i}')} AS {quote_ident(f'c{i}')}"
            for i in range(len(r_cols))
        )
        sql = (
            f"SELECT {lp} FROM ({left_sql}) AS {quote_ident(la)} "
            f"UNION ALL "
            f"SELECT {rp} FROM ({right_sql}) AS {quote_ident(ra)}"
        )
        return sql, l_cols

    if op == "distinct":
        sub_sql, cols = query_to_sql(query["from"], tables_by_name, aliases)
        d_alias = aliases.fresh("d")
        proj = ", ".join(
            f"{quote_ident(d_alias)}.{quote_ident(f'c{i}')} AS {quote_ident(f'c{i}')}"
            for i in range(len(cols))
        )
        return f"SELECT DISTINCT {proj} FROM ({sub_sql}) AS {quote_ident(d_alias)}", cols

    raise ValueError(f"unknown query op {op!r}")


def _base_col_for_expr(
    e_node: dict[str, Any], in_cols: list[dict[str, Any]], idx: int
) -> dict[str, Any]:
    if e_node.get("op") == "col":
        return in_cols[_exact_nat(e_node["index"])]
    if e_node.get("op") == "col_name":
        return in_cols[resolve_column_py(in_cols, e_node.get("qualifier"), e_node["name"])]
    return {"name": f"col_{idx}", "qualifier": None, "type": "bool"}


def _sqlite_param(datum: Any, col_type: SqlType) -> int | str | None:
    if datum is None:
        return None
    if col_type == "bool":
        if not isinstance(datum, bool):
            raise ValueError(f"expected bool cell, got {datum!r}")
        return 1 if datum else 0
    if col_type == "int":
        z = _parse_tagged_int(datum) if isinstance(datum, dict) else datum
        if isinstance(z, bool) or not isinstance(z, int) or not (-(1 << 63) <= z < (1 << 63)):
            raise ValueError(f"expected signed 64-bit int cell, got {datum!r}")
        return z
    if col_type == "text":
        if not isinstance(datum, str):
            raise ValueError(f"expected str cell, got {datum!r}")
        return datum
    raise ValueError(f"unsupported column type {col_type!r}")


def execute_sqlite(
    spec: dict[str, Any], query_override: dict[str, Any] | None = None
) -> list[tuple[Any, ...]]:
    """Populate an in-memory SQLite database from `spec['tables']` and run `spec['query']`."""
    tables = spec["tables"]
    tables_by_name = {t["name"]: t for t in tables}
    sql, _ = query_to_sql(query_override or spec["query"], tables_by_name)
    conn = sqlite3.connect(":memory:")
    try:
        cur = conn.cursor()
        for tbl in tables:
            cols = tbl["columns"]
            if not cols:
                raise ValueError("SQLite does not support zero-column tables")
            col_defs = ", ".join(
                f"{quote_ident(f'c{i}')} {'TEXT' if c['type'] == 'text' else 'INTEGER'}"
                for i, c in enumerate(cols)
            )
            tname = quote_ident("tbl_" + tbl["name"])
            cur.execute(f"CREATE TABLE {tname} ({col_defs}) STRICT")
            rows = tbl.get("rows", [])
            if rows:
                placeholders = ", ".join("?" for _ in cols)
                params = [
                    tuple(_sqlite_param(cell, col["type"]) for cell, col in zip(r, cols))
                    for r in rows
                ]
                cur.executemany(f"INSERT INTO {tname} VALUES ({placeholders})", params)
        cur.execute(sql)
        return cur.fetchall()
    finally:
        conn.close()


# --- `sql_eval` subprocess interface -------------------------------------------------------------


def invoke_sql_eval(
    sql_eval_bin: Path,
    spec: dict[str, Any],
    *,
    simplify: bool = True,
    join_size: bool = True,
    allow_ill_typed: bool = False,
    timeout: float = 30.0,
) -> tuple[int, dict[str, Any], str]:
    cmd = [str(sql_eval_bin)]
    if simplify:
        cmd.append("--simplify")
    if join_size:
        cmd.append("--join-size")
    if allow_ill_typed:
        cmd.append("--allow-ill-typed")
    payload = json.dumps(spec, ensure_ascii=False, separators=(",", ":"))
    proc = subprocess.run(
        cmd, input=payload, capture_output=True, text=True, timeout=timeout, check=False
    )
    out = json.loads(proc.stdout) if proc.stdout.strip() else {}
    return proc.returncode, out, proc.stderr


def invoke_sql_eval_batch(
    sql_eval_bin: Path,
    specs: list[dict[str, Any]],
    *,
    simplify: bool = True,
    join_size: bool = True,
    timeout: float = 120.0,
) -> list[tuple[int, dict[str, Any]]]:
    """Evaluate a list of JSON specifications in a single `sql_eval --batch` process."""
    if not specs:
        return []
    cmd = [str(sql_eval_bin), "--batch"]
    if simplify:
        cmd.append("--simplify")
    if join_size:
        cmd.append("--join-size")
    payload = (
        "\n".join(json.dumps(s, ensure_ascii=False, separators=(",", ":")) for s in specs) + "\n"
    )
    proc = subprocess.run(
        cmd, input=payload, capture_output=True, text=True, timeout=timeout, check=False
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"sql_eval --batch failed (exit {proc.returncode}): {proc.stderr.strip()}"
        )
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(specs):
        raise RuntimeError(f"sql_eval --batch returned {len(lines)} lines for {len(specs)} specs")
    results: list[tuple[int, dict[str, Any]]] = []
    for ln in lines:
        obj = json.loads(ln)
        exit_code = int(obj.get("exitCode", 0 if obj.get("status") == "ok" else 1))
        results.append((exit_code, obj))
    return results


# --- AST builder helpers -------------------------------------------------------------------------


def e_lit(v: int | str | bool | dict[str, str]) -> dict[str, Any]:
    return {"op": "lit", "value": v}


def e_null(t: SqlType) -> dict[str, Any]:
    return {"op": "null", "type": t}


def e_col(i: int) -> dict[str, Any]:
    return {"op": "col", "index": i}


def e_col_name(name: str, qualifier: str | None = None) -> dict[str, Any]:
    d: dict[str, Any] = {"op": "col_name", "name": name}
    if qualifier is not None:
        d["qualifier"] = qualifier
    return d


def e_un(op: str, arg: dict[str, Any]) -> dict[str, Any]:
    return {"op": "unary", "unop": op, "arg": arg}


def e_bin(op: str, left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    return {"op": "binary", "binop": op, "left": left, "right": right}


def e_in(arg: dict[str, Any], vs: list[Any]) -> dict[str, Any]:
    return {"op": "in", "arg": arg, "list": vs}


def e_case(w: dict[str, Any], t: dict[str, Any], el: dict[str, Any]) -> dict[str, Any]:
    return {"op": "case", "when": w, "then": t, "else": el}


def q_table(name: str) -> dict[str, Any]:
    return {"op": "table", "name": name}


def q_select(sub: dict[str, Any], pred: dict[str, Any]) -> dict[str, Any]:
    return {"op": "select", "from": sub, "where": pred}


def q_project(sub: dict[str, Any], exprs: list[dict[str, Any]]) -> dict[str, Any]:
    return {"op": "project", "from": sub, "exprs": exprs}


def q_join(
    left: dict[str, Any],
    right: dict[str, Any],
    *,
    on: dict[str, Any] | None = None,
    eq_cols: list[int] | None = None,
) -> dict[str, Any]:
    d: dict[str, Any] = {"op": "join", "left": left, "right": right}
    if eq_cols is not None:
        d["eq_cols"] = eq_cols
    elif on is not None:
        d["on"] = on
    return d


def q_union_all(left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    return {"op": "union_all", "left": left, "right": right}


def q_distinct(sub: dict[str, Any]) -> dict[str, Any]:
    return {"op": "distinct", "from": sub}


def make_col(name: str, col_type: SqlType, qualifier: str | None = None) -> dict[str, Any]:
    c: dict[str, Any] = {"name": name, "type": col_type}
    if qualifier is not None:
        c["qualifier"] = qualifier
    return c


# --- Curated adversarial edge-case corpus --------------------------------------------------------


def curated_cases() -> list[DiffCase]:
    """Hand-crafted edge cases targeting classic SQL traps and optimizer rewrite laws."""
    cases: list[DiffCase] = []

    def add(name: str, category: str, tables: list[dict[str, Any]], query: dict[str, Any]) -> None:
        cases.append(DiffCase(name=name, category=category, spec={"tables": tables, "query": query}))

    truth_rows = [[a, b] for a in (False, None, True) for b in (False, None, True)]
    truth_tbl = [{
        "name": "tv",
        "columns": [make_col("a", "bool"), make_col("b", "bool")],
        "rows": truth_rows,
    }]

    # 1. Full Kleene AND / OR / NOT truth-table output + De Morgan + Kleene laws.
    add(
        "kleene_full_truth_table",
        "kleene_3vl",
        truth_tbl,
        q_project(
            q_table("tv"),
            [
                e_col(0),
                e_col(1),
                e_bin("and", e_col(0), e_col(1)),
                e_bin("or", e_col(0), e_col(1)),
                e_un("not", e_col(0)),
                e_un("not", e_bin("and", e_col(0), e_col(1))),
                e_un("not", e_bin("or", e_col(0), e_col(1))),
                e_bin("or", e_col(0), e_un("not", e_col(0))),
                e_bin("and", e_col(0), e_un("not", e_col(0))),
            ],
        ),
    )
    # 2. Excluded middle fails in WHERE: `a OR NOT a` drops all 3 rows where `a IS NULL`.
    add(
        "kleene_excluded_middle_where",
        "kleene_3vl",
        truth_tbl,
        q_select(q_table("tv"), e_bin("or", e_col(0), e_un("not", e_col(0)))),
    )
    # 3. `WHERE` connectives and simplifier Boolean identities/absorptions.
    for label, pred in (
        ("kleene_where_and", e_bin("and", e_col(0), e_col(1))),
        ("kleene_where_or", e_bin("or", e_col(0), e_col(1))),
        ("kleene_where_not_and", e_un("not", e_bin("and", e_col(0), e_col(1)))),
        ("kleene_simplifier_identities", e_bin(
            "or",
            e_bin("and", e_col(0), e_lit(True)),
            e_bin("and", e_col(1), e_lit(False)),
        )),
        ("kleene_simplifier_absorb_true", e_bin("or", e_col(0), e_lit(True))),
        ("kleene_double_not", e_un("not", e_un("not", e_col(0)))),
    ):
        add(label, "kleene_3vl", truth_tbl, q_select(q_table("tv"), pred))

    # NULL comparisons, IS NULL / IS NOT NULL, negated comparisons.
    null_ints = [{
        "name": "ni",
        "columns": [make_col("x", "int"), make_col("y", "int")],
        "rows": [
            [None, None],
            [None, 0],
            [None, 1],
            [0, None],
            [0, 0],
            [1, 1],
            [1, -1],
            [-5, -5],
            [-5, 3],
            [1, 1],
        ],
    }]
    add(
        "null_eq_ne_comparisons",
        "null_cmp",
        null_ints,
        q_project(
            q_table("ni"),
            [
                e_bin("eq", e_col(0), e_col(1)),
                e_bin("ne", e_col(0), e_col(1)),
                e_bin("eq", e_col(0), e_null("int")),
                e_bin("ne", e_col(0), e_lit(1)),
                e_un("not", e_bin("lt", e_col(0), e_col(1))),
                e_un("not", e_bin("eq", e_col(0), e_col(1))),
                e_un("is_null", e_col(0)),
                e_un("is_not_null", e_col(1)),
                e_un("not", e_un("is_null", e_col(0))),
                e_un("not", e_un("is_not_null", e_col(1))),
            ],
        ),
    )
    add(
        "where_null_eq_null_drops_all_nulls",
        "null_cmp",
        null_ints,
        q_select(q_table("ni"), e_bin("eq", e_col(0), e_col(1))),
    )
    add(
        "where_null_ne_one_drops_nulls",
        "null_cmp",
        null_ints,
        q_select(q_table("ni"), e_bin("ne", e_col(0), e_lit(1))),
    )

    # Arithmetic with NULLs, negative truncating division/modulo, and `NULL * 0 = NULL`.
    arith_tbl = [{
        "name": "ar",
        "columns": [make_col("a", "int"), make_col("b", "int")],
        "rows": [
            [-7, 2],
            [7, -2],
            [-7, -2],
            [7, 2],
            [0, 5],
            [-1, 3],
            [100, -7],
            [None, 0],
            [None, 3],
            [5, None],
        ],
    }]
    add(
        "arith_trunc_div_mod_and_null",
        "arithmetic",
        arith_tbl,
        q_project(
            q_table("ar"),
            [
                e_bin("add", e_col(0), e_col(1)),
                e_bin("sub", e_col(0), e_col(1)),
                e_bin("mul", e_col(0), e_lit(0)),
                e_bin("add", e_col(0), e_lit(0)),
                e_bin("sub", e_col(0), e_lit(0)),
                e_bin("mul", e_lit(1), e_col(0)),
                e_un("neg", e_un("neg", e_col(0))),
                e_bin("div", e_col(0), e_lit(2)),
                e_bin("div", e_col(0), e_lit(-3)),
                e_bin("mod", e_col(0), e_lit(2)),
                e_bin("mod", e_col(0), e_lit(-3)),
                e_case(
                    e_bin("eq", e_col(1), e_lit(0)),
                    e_bin("div", e_col(0), e_col(1)),
                    e_bin("div", e_col(0), e_col(1)),
                ),
                e_case(
                    e_bin("eq", e_col(1), e_lit(0)),
                    e_bin("mod", e_col(0), e_col(1)),
                    e_bin("mod", e_col(0), e_col(1)),
                ),
            ],
        ),
    )

    # 3-valued IN / NOT IN with empty list, singleton, and NULL elements.
    add(
        "three_valued_in_and_not_in",
        "in_list",
        null_ints,
        q_project(
            q_table("ni"),
            [
                e_in(e_col(0), []),
                e_un("not", e_in(e_col(0), [])),
                e_in(e_col(0), [None]),
                e_in(e_col(0), [1]),
                e_in(e_col(0), [0, 1]),
                e_in(e_col(0), [0, None]),
                e_un("not", e_in(e_col(0), [0, None])),
                e_in(e_lit(2), [1, None]),
                e_in(e_null("int"), []),
            ],
        ),
    )
    add(
        "where_not_in_with_null_is_empty",
        "in_list",
        null_ints,
        q_select(q_table("ni"), e_un("not", e_in(e_col(0), [0, None]))),
    )

    # Text binary codepoint comparison, numeric-looking strings, quotes, Unicode, concat + NULL.
    text_tbl = [{
        "name": "tx",
        "columns": [make_col("s", "text"), make_col("t", "text")],
        "rows": [
            ["", ""],
            ["", "a"],
            ["B", "a"],
            ["10", "2"],
            ["01", "1"],
            ["a'b", "a'b"],
            ["café", "cafe"],
            ["λ", "z"],
            [None, "x"],
            ["x", None],
            [None, None],
        ],
    }]
    add(
        "text_codepoint_order_and_concat",
        "text",
        text_tbl,
        q_project(
            q_table("tx"),
            [
                e_bin("eq", e_col(0), e_col(1)),
                e_bin("lt", e_col(0), e_col(1)),
                e_bin("le", e_col(0), e_col(1)),
                e_bin("gt", e_col(0), e_col(1)),
                e_bin("ge", e_col(0), e_col(1)),
                e_bin("concat", e_col(0), e_col(1)),
                e_in(e_col(0), ["1", "2", "a'b", None]),
            ],
        ),
    )

    # Boolean ordering (`false < true`) and CASE WHEN with NULL condition + short-circuiting.
    add(
        "bool_ordering_and_case_when",
        "case_when",
        truth_tbl,
        q_project(
            q_table("tv"),
            [
                e_bin("lt", e_col(0), e_col(1)),
                e_bin("eq", e_col(0), e_col(1)),
                e_case(e_col(0), e_lit("T"), e_lit("F_or_NULL")),
                e_case(e_lit(True), e_col(0), e_col(1)),
                e_case(e_lit(False), e_col(0), e_col(1)),
                e_case(e_null("bool"), e_lit(10), e_lit(20)),
                e_case(e_lit(True), e_lit(42), e_bin("div", e_lit(1), e_lit(0))),
                e_case(e_null("bool"), e_bin("div", e_lit(1), e_lit(0)), e_lit(99)),
            ],
        ),
    )

    # Bag multiplicities vs DISTINCT with NULLs in various positions.
    bag_tbl = [{
        "name": "bg",
        "columns": [make_col("a", "int"), make_col("b", "text"), make_col("c", "bool")],
        "rows": [
            [1, "x", True],
            [1, "x", True],
            [1, "x", True],
            [None, "x", None],
            [None, "x", None],
            [None, None, None],
            [None, None, None],
            [1, None, False],
            [2, "x", True],
        ],
    }]
    add("bag_preserves_duplicates_on_project", "bag_distinct", bag_tbl,
        q_project(q_table("bg"), [e_col(1), e_col(2)]))
    add("distinct_dedups_null_tuples", "bag_distinct", bag_tbl, q_distinct(q_table("bg")))
    add("distinct_after_project_with_nulls", "bag_distinct", bag_tbl,
        q_distinct(q_project(q_table("bg"), [e_col(0), e_col(2)])))
    add("select_pushed_below_distinct", "bag_distinct", bag_tbl,
        q_select(q_distinct(q_table("bg")), e_bin("eq", e_col(1), e_lit("x"))))

    # Equijoins, cross joins, multi-way joins with shadowed names, self-join (F2 moment).
    join_tbls = [
        {
            "name": "r",
            "columns": [make_col("k", "int", "r"), make_col("name", "text", "r")],
            "rows": [
                [1, "r1a"],
                [1, "r1b"],
                [2, "r2"],
                [None, "rnull1"],
                [None, "rnull2"],
                [4, "r4"],
                [1, "r1a"],
            ],
        },
        {
            "name": "s",
            "columns": [
                make_col("k", "int", "s"),
                make_col("name", "text", "s"),
                make_col("ok", "bool", "s"),
            ],
            "rows": [
                [1, "s1a", True],
                [1, "s1b", False],
                [2, "s2", None],
                [None, "snull", True],
                [3, "s3", True],
            ],
        },
        {
            "name": "u",
            "columns": [make_col("k", "int", "u"), make_col("name", "text", "u")],
            "rows": [[1, "u1"], [1, "u1_dup"], [2, "u2"], [None, "unull"]],
        },
        {
            "name": "empty_t",
            "columns": [make_col("k", "int", "empty_t"), make_col("v", "text", "empty_t")],
            "rows": [],
        },
    ]
    add("equijoin_dup_and_null_keys", "joins", join_tbls,
        q_join(q_table("r"), q_table("s"), eq_cols=[0, 0]))
    add("self_equijoin_f2_moment", "joins", join_tbls,
        q_join(q_table("r"), q_table("r"), eq_cols=[0, 0]))
    add("cross_join_bag_product", "joins", join_tbls,
        q_join(q_table("s"), q_table("u")))
    add(
        "select_over_cross_join_becomes_inner_join",
        "joins",
        join_tbls,
        q_select(
            q_join(q_table("r"), q_table("s")),
            e_bin("and", e_bin("eq", e_col(0), e_col(2)), e_col(4)),
        ),
    )
    add(
        "select_pushdown_left_and_right_of_join",
        "joins",
        join_tbls,
        q_select(
            q_select(
                q_join(q_table("r"), q_table("s"), eq_cols=[0, 0]),
                e_bin("ne", e_col_name("name", "r"), e_lit("r1b")),
            ),
            e_un("is_not_null", e_col_name("ok", "s")),
        ),
    )
    add(
        "three_way_join_shadowed_column_names",
        "joins",
        join_tbls,
        q_project(
            q_join(
                q_join(q_table("r"), q_table("s"), eq_cols=[0, 0]),
                q_table("u"),
                on=e_bin("eq", e_col_name("k", "s"), e_col_name("k", "u")),
            ),
            [
                {"expr": e_col_name("name", "r"), "alias": "r_name"},
                {"expr": e_col_name("name", "s"), "alias": "s_name"},
                {"expr": e_col_name("name", "u"), "alias": "u_name"},
                {"expr": e_col_name("ok", "s"), "alias": "s_ok"},
            ],
        ),
    )
    add("join_with_empty_table", "empty", join_tbls,
        q_join(q_table("r"), q_table("empty_t"), eq_cols=[0, 0]))
    add("empty_table_skips_div_by_zero", "empty", join_tbls,
        q_select(
            q_table("empty_t"),
            e_bin("eq", e_bin("div", e_lit(1), e_lit(0)), e_lit(1)),
        ))

    # UNION ALL + simplifier pushdown & projection fusion + unsafe guard.
    add(
        "union_all_with_duplicates_and_pushdown",
        "union_all",
        join_tbls,
        q_select(
            q_union_all(q_union_all(q_table("r"), q_table("u")), q_table("empty_t")),
            e_bin("or", e_bin("eq", e_col(0), e_lit(1)), e_un("is_null", e_col(0))),
        ),
    )
    add("distinct_over_union_all", "union_all", join_tbls,
        q_distinct(q_union_all(q_table("r"), q_table("r"))))
    add(
        "fuse_stacked_projections_and_push_where",
        "simplify",
        arith_tbl,
        q_select(
            q_project(
                q_project(
                    q_table("ar"),
                    [e_bin("add", e_col(0), e_lit(1)), e_bin("sub", e_col(1), e_lit(0))],
                ),
                [e_bin("mul", e_col(0), e_lit(2)), e_bin("add", e_col(0), e_col(1))],
            ),
            e_bin("gt", e_col(0), e_lit(0)),
        ),
    )
    add("identity_projection_dropped_by_simplifier", "simplify", join_tbls,
        q_project(q_table("r"), [e_col(0), e_col(1)]))
    nonzero_div_tbl = [{
        "name": "nz",
        "columns": [make_col("a", "int"), make_col("d", "int")],
        "rows": [[10, 2], [-9, 4], [None, 3], [6, -3]],
    }]
    add(
        "unsafe_column_division_blocks_unsound_rewrite",
        "simplify",
        nonzero_div_tbl,
        q_select(
            q_project(q_table("nz"), [e_bin("div", e_col(0), e_col(1)), e_col(1)]),
            e_bin("and", e_bin("gt", e_col(0), e_lit(-5)), e_lit(True)),
        ),
    )

    return cases


def boundary_cases() -> list[BoundaryCase]:
    """Standalone `expr`, schema/typing rejection and intentional SQLite model-boundary checks."""
    one_col = [{"name": "t", "columns": [make_col("x", "int")], "rows": [[1], [2], [1]]}]
    empty_col = [{"name": "t", "columns": [make_col("x", "int")], "rows": []}]
    shadow_join = [
        {"name": "r", "columns": [make_col("id", "int", "r")], "rows": [[1]]},
        {"name": "s", "columns": [make_col("id", "int", "s")], "rows": [[1]]},
    ]
    return [
        # Standalone `expr` checks: Kleene 3VL CASE/IN/||, truncating div/mod, and NULL / 0 = NULL.
        BoundaryCase(
            name="expr_kleene_3vl_in_case_concat",
            spec={
                "context": ["int", "bool", "text"],
                "row": [None, None, "ab"],
                "expr": e_case(
                    e_bin(
                        "or",
                        e_bin("and", e_col(1), e_lit(False)),
                        e_un("not", e_in(e_col(0), [1, None])),
                    ),
                    e_lit("bad"),
                    e_bin("concat", e_col(2), e_lit("cd")),
                ),
            },
            expect_code=0,
            expect_status="ok",
            expect_value="abcd",
        ),
        BoundaryCase(
            name="expr_trunc_div_mod_negative",
            spec={
                "context": ["int"],
                "row": [-7],
                "expr": e_bin(
                    "add",
                    e_bin("mul", e_bin("div", e_col(0), e_lit(2)), e_lit(10)),
                    e_bin("sub", e_bin("mod", e_col(0), e_lit(2)), e_un("neg", e_lit(0))),
                ),
            },
            expect_code=0,
            expect_status="ok",
            expect_value=-31,
        ),
        BoundaryCase(
            name="expr_null_div_zero_is_null",
            spec={
                "context": ["int"],
                "row": [0],
                "expr": e_bin("div", e_null("int"), e_col(0)),
            },
            expect_code=0,
            expect_status="ok",
            expect_value=None,
            sqlite_sql="SELECT NULL / 0",
            expect_sqlite_rows=[(None,)],
        ),
        # Zero-column projection keeps bag row count; DISTINCT collapses non-empty bag to 1 row.
        BoundaryCase(
            name="zero_col_project_keeps_multiplicity",
            spec={"tables": one_col, "query": q_project(q_table("t"), [])},
            expect_code=0,
            expect_status="ok",
            expect_row_count=3,
        ),
        BoundaryCase(
            name="zero_col_distinct_nonempty_is_one",
            spec={"tables": one_col, "query": q_distinct(q_project(q_table("t"), []))},
            expect_code=0,
            expect_status="ok",
            expect_row_count=1,
        ),
        BoundaryCase(
            name="zero_col_distinct_empty_is_zero",
            spec={"tables": empty_col, "query": q_distinct(q_project(q_table("t"), []))},
            expect_code=0,
            expect_status="ok",
            expect_row_count=0,
        ),
        # Division by zero: Cslib.SQL raises divisionByZero; SQLite returns NULL.
        BoundaryCase(
            name="div_by_zero_strict_vs_sqlite_null",
            spec={
                "tables": one_col,
                "query": q_project(q_table("t"), [e_bin("div", e_col(0), e_lit(0))]),
            },
            expect_code=1,
            expect_status="eval_error",
            expect_error="divisionByZero",
            sqlite_sql="SELECT 1 / 0",
            expect_sqlite_rows=[(None,)],
        ),
        BoundaryCase(
            name="mod_by_zero_strict_vs_sqlite_null",
            spec={
                "tables": one_col,
                "query": q_project(q_table("t"), [e_bin("mod", e_col(0), e_lit(0))]),
            },
            expect_code=1,
            expect_status="eval_error",
            expect_error="divisionByZero",
            sqlite_sql="SELECT 1 % 0",
            expect_sqlite_rows=[(None,)],
        ),
        # Unbounded Int in Cslib.SQL beyond SQLite's signed 64-bit limit (2^100 + 2^100 = 2^101).
        BoundaryCase(
            name="unbounded_int_beyond_int64",
            spec={
                "context": ["int"],
                "row": [{"int": str(1 << 100)}],
                "expr": e_bin("add", e_col(0), e_col(0)),
            },
            expect_code=0,
            expect_status="ok",
            expect_value=1 << 101,
        ),
        # Schema conformance checks on tables and standalone rows.
        BoundaryCase(
            name="nonconforming_database_rejected",
            spec={
                "tables": [{"name": "bad", "columns": [make_col("x", "int")], "rows": [["oops"]]}],
                "query": q_table("bad"),
            },
            expect_code=1,
            expect_status="schema_error",
            expect_error="databaseDoesNotConform",
        ),
        BoundaryCase(
            name="nonconforming_row_rejected",
            spec={"context": ["bool"], "row": [1], "expr": e_col(0)},
            expect_code=1,
            expect_status="schema_error",
            expect_error="rowDoesNotConform",
        ),
        # Static typing vs SQLite's dynamic affinity.
        BoundaryCase(
            name="cross_type_comparison_rejected",
            spec={
                "tables": one_col,
                "query": q_select(q_table("t"), e_bin("eq", e_col(0), e_lit("1"))),
            },
            expect_code=1,
            expect_status="type_error",
            expect_error="illTypedQuery",
        ),
        BoundaryCase(
            name="cross_type_runtime_mismatch_when_allowed",
            spec={
                "tables": one_col,
                "query": q_select(q_table("t"), e_bin("eq", e_col(0), e_lit("1"))),
            },
            expect_code=1,
            expect_status="eval_error",
            expect_error="typeMismatch",
            allow_ill_typed=True,
        ),
        BoundaryCase(
            name="non_bool_where_rejected",
            spec={"tables": one_col, "query": q_select(q_table("t"), e_col(0))},
            expect_code=1,
            expect_status="type_error",
            expect_error="illTypedQuery",
        ),
        BoundaryCase(
            name="mixed_type_union_all_rejected",
            spec={
                "tables": [
                    {"name": "a", "columns": [make_col("x", "int")], "rows": [[1]]},
                    {"name": "b", "columns": [make_col("x", "text")], "rows": [["1"]]},
                ],
                "query": q_union_all(q_table("a"), q_table("b")),
            },
            expect_code=1,
            expect_status="type_error",
            expect_error="illTypedQuery",
        ),
        BoundaryCase(
            name="ambiguous_unqualified_join_col_rejected",
            spec={
                "tables": shadow_join,
                "query": q_project(q_join(q_table("r"), q_table("s")), [e_col_name("id")]),
            },
            expect_code=2,
            expect_status="",
        ),
        BoundaryCase(
            name="doc_with_both_query_and_expr_rejected",
            spec={
                "tables": one_col,
                "query": q_table("t"),
                "context": ["int"],
                "row": [1],
                "expr": e_col(0),
            },
            expect_code=2,
            expect_status="",
        ),
    ]


# --- Seeded random type-directed schema, expression and query generator --------------------------


def _rand_nonnull(rng: random.Random, t: SqlType) -> int | str | bool:
    if t == "int":
        return rng.choice(INT_POOL)
    if t == "text":
        return rng.choice(TEXT_POOL)
    return rng.choice((False, True))


def _rand_datum(rng: random.Random, t: SqlType, null_prob: float = 0.28) -> int | str | bool | None:
    if rng.random() < null_prob:
        return None
    return _rand_nonnull(rng, t)


def _rand_expr(
    rng: random.Random,
    ctx: list[SqlType],
    want: SqlType,
    depth: int,
    *,
    arith_budget: int = 2,
    allow_mul: bool = True,
) -> dict[str, Any]:
    """Generate a well-typed `Expr` of type `want` over `ctx`, safe against division by zero and
    bounded in integer magnitude so SQLite 64-bit `INTEGER` never overflows."""
    matching_cols = [i for i, t in enumerate(ctx) if t == want]

    if depth <= 0:
        roll = rng.random()
        if matching_cols and roll < 0.55:
            return e_col(rng.choice(matching_cols))
        if roll < 0.75:
            return e_null(want)
        return e_lit(_rand_nonnull(rng, want))

    kw = {"arith_budget": arith_budget, "allow_mul": allow_mul}

    # Sprinkle simplifier-triggering idioms (~20% of internal nodes).
    if rng.random() < 0.20:
        sub = _rand_expr(rng, ctx, want, depth - 1, **kw)
        if want == "bool":
            choice = rng.randrange(6)
            if choice == 0:
                return e_bin("and", sub, e_lit(True))
            if choice == 1:
                return e_bin("and", sub, e_lit(False))
            if choice == 2:
                return e_bin("or", sub, e_lit(False))
            if choice == 3:
                return e_bin("or", e_lit(True), sub)
            if choice == 4:
                return e_un("not", e_un("not", sub))
            any_t = rng.choice(SQL_TYPES)
            any_e = _rand_expr(rng, ctx, any_t, depth - 1, **kw)
            return e_un("not", e_un(rng.choice(("is_null", "is_not_null")), any_e))
        if want == "int":
            choice = rng.randrange(4)
            if choice == 0:
                return e_bin("add", sub, e_lit(0))
            if choice == 1:
                return e_bin("sub", sub, e_lit(0))
            if choice == 2:
                return e_bin("mul", sub, e_lit(1))
            return e_un("neg", e_un("neg", sub))
        c_lit = rng.choice((e_lit(True), e_lit(False), e_null("bool")))
        other = _rand_expr(rng, ctx, "text", depth - 1, **kw)
        return e_case(c_lit, sub, other)

    if want == "bool":
        kind = rng.choice(("cmp", "and", "or", "not", "null_test", "in", "case", "leaf"))
        if kind == "leaf":
            return _rand_expr(rng, ctx, "bool", 0)
        if kind == "not":
            return e_un("not", _rand_expr(rng, ctx, "bool", depth - 1, **kw))
        if kind in ("and", "or"):
            return e_bin(
                kind,
                _rand_expr(rng, ctx, "bool", depth - 1, **kw),
                _rand_expr(rng, ctx, "bool", depth - 1, **kw),
            )
        if kind == "null_test":
            arg_t = rng.choice(ctx) if ctx and rng.random() < 0.8 else rng.choice(SQL_TYPES)
            return e_un(
                rng.choice(("is_null", "is_not_null")),
                _rand_expr(rng, ctx, arg_t, depth - 1, **kw),
            )
        if kind == "cmp":
            arg_t = rng.choice(ctx) if ctx and rng.random() < 0.8 else rng.choice(SQL_TYPES)
            e = e_bin(
                rng.choice(CMP_OPS),
                _rand_expr(rng, ctx, arg_t, depth - 1, **kw),
                _rand_expr(rng, ctx, arg_t, depth - 1, **kw),
            )
            return e_un("not", e) if rng.random() < 0.25 else e
        if kind == "in":
            arg_t = rng.choice(ctx) if ctx and rng.random() < 0.8 else rng.choice(SQL_TYPES)
            vs = [_rand_datum(rng, arg_t, null_prob=0.3) for _ in range(rng.choice((0, 1, 2, 3, 4)))]
            e = e_in(_rand_expr(rng, ctx, arg_t, depth - 1, **kw), vs)
            return e_un("not", e) if rng.random() < 0.35 else e
        return e_case(
            _rand_expr(rng, ctx, "bool", depth - 1, **kw),
            _rand_expr(rng, ctx, "bool", depth - 1, **kw),
            _rand_expr(rng, ctx, "bool", depth - 1, **kw),
        )

    if want == "int":
        choices = ["case", "leaf", "neg"]
        if arith_budget > 0:
            choices.extend(["add_sub", "div_mod"])
            if allow_mul:
                choices.append("mul")
        kind = rng.choice(choices)
        if kind == "leaf":
            return _rand_expr(rng, ctx, "int", 0)
        if kind == "neg":
            return e_un("neg", _rand_expr(rng, ctx, "int", depth - 1, **kw))
        if kind == "add_sub":
            next_kw = {"arith_budget": arith_budget - 1, "allow_mul": allow_mul}
            return e_bin(
                rng.choice(("add", "sub")),
                _rand_expr(rng, ctx, "int", depth - 1, **next_kw),
                _rand_expr(rng, ctx, "int", depth - 1, **next_kw),
            )
        if kind == "mul":
            leaf_kw = {"arith_budget": 0, "allow_mul": False}
            return e_bin(
                "mul",
                _rand_expr(rng, ctx, "int", depth - 1, **leaf_kw),
                _rand_expr(rng, ctx, "int", depth - 1, **leaf_kw),
            )
        if kind == "div_mod":
            divisor = rng.choice((-7, -5, -3, -2, -1, 1, 2, 3, 4, 5, 7))
            return e_bin(
                rng.choice(ARITH_DIV),
                _rand_expr(rng, ctx, "int", depth - 1, arith_budget=arith_budget - 1, allow_mul=allow_mul),
                e_lit(divisor),
            )
        return e_case(
            _rand_expr(rng, ctx, "bool", depth - 1, **kw),
            _rand_expr(rng, ctx, "int", depth - 1, **kw),
            _rand_expr(rng, ctx, "int", depth - 1, **kw),
        )

    # want == "text"
    kind = rng.choice(("concat", "case", "leaf"))
    if kind == "leaf" or arith_budget <= 0:
        return _rand_expr(rng, ctx, "text", 0)
    if kind == "concat":
        next_kw = {"arith_budget": arith_budget - 1, "allow_mul": allow_mul}
        return e_bin(
            "concat",
            _rand_expr(rng, ctx, "text", depth - 1, **next_kw),
            _rand_expr(rng, ctx, "text", depth - 1, **next_kw),
        )
    return e_case(
        _rand_expr(rng, ctx, "bool", depth - 1, **kw),
        _rand_expr(rng, ctx, "text", depth - 1, **kw),
        _rand_expr(rng, ctx, "text", depth - 1, **kw),
    )


def _rand_tables(rng: random.Random) -> list[dict[str, Any]]:
    ntables = rng.choice((1, 2, 2, 3))
    int_keys = [-1, 0, 1, 2, 3]
    text_keys = ["", "a", "b", "1", "01"]
    col_name_pool = ("id", "k", "val", "tag", "flag")
    tables: list[dict[str, Any]] = []
    for ti in range(ntables):
        tname = f"t{ti}"
        ncols = rng.randint(1, 4)
        used: set[str] = set()
        cols: list[dict[str, Any]] = []
        for ci in range(ncols):
            base = rng.choice(col_name_pool)
            cname = base if base not in used else f"{base}_{ci}"
            used.add(cname)
            ctype = "int" if ci == 0 and rng.random() < 0.6 else rng.choice(SQL_TYPES)
            cols.append(make_col(cname, ctype, tname))
        nrows = rng.choices((0, 1, 2, 3, 4, 5, 6), weights=(1, 1, 2, 3, 3, 2, 1))[0]
        rows: list[list[Any]] = []
        for _ in range(nrows):
            if rows and rng.random() < 0.25:
                rows.append(list(rng.choice(rows)))
                continue
            row: list[Any] = []
            for ci, col in enumerate(cols):
                ct = col["type"]
                if rng.random() < 0.28:
                    row.append(None)
                elif ci == 0 and ct == "int":
                    row.append(rng.choice(int_keys))
                elif ci == 0 and ct == "text":
                    row.append(rng.choice(text_keys))
                else:
                    row.append(_rand_nonnull(rng, ct))
            rows.append(row)
        tables.append({"name": tname, "columns": cols, "rows": rows})
    return tables


def _rand_query(
    rng: random.Random,
    tables: list[dict[str, Any]],
    depth: int,
    target_ctx: list[SqlType] | None = None,
    *,
    allow_join: bool = True,
) -> tuple[dict[str, Any], list[SqlType]]:
    """Generate a well-typed query (matching `target_ctx` when supplied for `UNION ALL`)."""
    # Only multiply directly above base tables so stacked projections grow linearly and never
    # approach SQLite's signed 64-bit integer ceiling.
    proj_kw = {"arith_budget": 1, "allow_mul": depth <= 1}

    if target_ctx is not None:
        same = [t for t in tables if [c["type"] for c in t["columns"]] == target_ctx]
        if same and (depth <= 0 or rng.random() < 0.45):
            q = q_table(rng.choice(same)["name"])
            if rng.random() < 0.5:
                q = q_select(q, _rand_expr(rng, target_ctx, "bool", rng.randint(1, 2), **proj_kw))
            return q, list(target_ctx)
        sub, sub_ctx = _rand_query(rng, tables, max(0, depth - 1), allow_join=allow_join)
        exprs = [
            _rand_expr(rng, sub_ctx, t, rng.randint(0, 2), arith_budget=1, allow_mul=sub["op"] == "table")
            for t in target_ctx
        ]
        return q_project(sub, exprs), list(target_ctx)

    if depth <= 0:
        t = rng.choice(tables)
        return q_table(t["name"]), [c["type"] for c in t["columns"]]

    ops = ["select", "project", "union_all", "distinct"]
    if allow_join:
        ops.extend(["join", "join"])
    op = rng.choice(ops)

    if op == "select":
        sub, ctx = _rand_query(rng, tables, depth - 1, allow_join=allow_join)
        pred_kw = {"arith_budget": 1, "allow_mul": sub["op"] == "table"}
        if len(ctx) >= 2 and rng.random() < 0.4:
            split = rng.randint(1, len(ctx) - 1)
            if rng.random() < 0.5:
                pred = _rand_expr(rng, ctx[:split], "bool", rng.randint(1, 2), **pred_kw)
            else:
                raw_pred = _rand_expr(rng, ctx[split:], "bool", rng.randint(1, 2), **pred_kw)
                pred = _shift_cols(raw_pred, split)
        else:
            pred = _rand_expr(rng, ctx, "bool", rng.randint(1, 3), **pred_kw)
        return q_select(sub, pred), ctx

    if op == "project":
        sub, ctx = _rand_query(rng, tables, depth - 1, allow_join=allow_join)
        on_base = sub["op"] == "table"
        out_arity = rng.randint(1, 4)
        out_ctx: list[SqlType] = []
        exprs: list[dict[str, Any]] = []
        for _ in range(out_arity):
            if rng.random() < 0.45:
                idx = rng.randrange(len(ctx))
                exprs.append(e_col(idx))
                out_ctx.append(ctx[idx])
            else:
                wt = rng.choice(SQL_TYPES)
                exprs.append(
                    _rand_expr(rng, ctx, wt, rng.randint(0, 2), arith_budget=2 if on_base else 1, allow_mul=on_base)
                )
                out_ctx.append(wt)
        return q_project(sub, exprs), out_ctx

    if op == "join":
        l_q, l_ctx = _rand_query(rng, tables, depth - 1, allow_join=depth >= 3)
        r_q, r_ctx = _rand_query(rng, tables, max(0, depth - 2), allow_join=False)
        full_ctx = l_ctx + r_ctx
        if len(full_ctx) > 8:
            keep = min(3, len(l_ctx))
            l_q = q_project(l_q, [e_col(i) for i in range(keep)])
            l_ctx = l_ctx[:keep]
            full_ctx = l_ctx + r_ctx
        eq_pairs = [(i, j) for i, lt in enumerate(l_ctx) for j, rt in enumerate(r_ctx) if lt == rt]
        mode = rng.choice(("equi", "equi", "on", "cross"))
        if mode == "equi" and eq_pairs:
            li, rj = rng.choice(eq_pairs)
            return q_join(l_q, r_q, eq_cols=[li, rj]), full_ctx
        if mode == "cross":
            return q_join(l_q, r_q), full_ctx
        on_pred = _rand_expr(rng, full_ctx, "bool", rng.randint(1, 2), arith_budget=1, allow_mul=False)
        return q_join(l_q, r_q, on=on_pred), full_ctx

    if op == "union_all":
        l_q, l_ctx = _rand_query(rng, tables, depth - 1, allow_join=False)
        r_q, _ = _rand_query(rng, tables, depth - 1, target_ctx=l_ctx, allow_join=False)
        return q_union_all(l_q, r_q), l_ctx

    sub, ctx = _rand_query(rng, tables, depth - 1, allow_join=allow_join)
    return q_distinct(sub), ctx


def _shift_cols(expr: dict[str, Any], offset: int) -> dict[str, Any]:
    op = expr.get("op")
    if op == "col":
        return e_col(int(expr["index"]) + offset)
    if op in ("lit", "null"):
        return expr
    if op == "unary":
        return e_un(expr["unop"], _shift_cols(expr["arg"], offset))
    if op == "binary":
        return e_bin(
            expr["binop"],
            _shift_cols(expr["left"], offset),
            _shift_cols(expr["right"], offset),
        )
    if op == "in":
        return e_in(_shift_cols(expr["arg"], offset), list(expr["list"]))
    if op == "case":
        return e_case(
            _shift_cols(expr["when"], offset),
            _shift_cols(expr["then"], offset),
            _shift_cols(expr["else"], offset),
        )
    return expr


def generate_random_cases(count: int, seed: int) -> list[DiffCase]:
    rng = random.Random(seed)
    cases: list[DiffCase] = []
    for i in range(count):
        tables = _rand_tables(rng)
        depth = rng.choices((1, 2, 3, 4), weights=(2, 4, 4, 2))[0]
        query, _ = _rand_query(rng, tables, depth)
        cases.append(
            DiffCase(
                name=f"random_seed{seed}_{i:04d}",
                category="random",
                spec={"tables": tables, "query": query},
            )
        )
    return cases


# --- Differential verification runner ------------------------------------------------------------


@dataclass
class SuiteReport:
    total_diff: int = 0
    curated_diff: int = 0
    random_diff: int = 0
    simplifier_rewrites: int = 0
    equijoin_checks: int = 0
    boundary_checks: int = 0
    elapsed_s: float = 0.0
    failures: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.failures


def verify_one_result(case: DiffCase, code: int, out: dict[str, Any]) -> tuple[bool, int, str | None]:
    """Compare one `sql_eval` result (raw + simplified + joinSize) against SQLite.

    Returns `(was_rewritten, equijoins_checked, error_or_none)`.
    """
    if code != 0 or out.get("status") != "ok":
        return False, 0, f"{case.name}: sql_eval failed (code={code}): {out}"
    if not out.get("wellTyped"):
        return False, 0, f"{case.name}: expected wellTyped=true, got {out}"

    col_types = [c["type"] for c in out["schema"]]
    lean_bag = bag_from_json_rows(out["rows"], col_types)
    reported_bag = bag_from_json_bag_field(out["bag"], col_types)
    if lean_bag != reported_bag:
        return False, 0, f"{case.name}: sql_eval `rows` vs `bag` mismatch"

    simp = out.get("simplified")
    if simp is None:
        return False, 0, f"{case.name}: missing `simplified` section"
    if simp.get("status") != "ok" or not simp.get("matchesRaw"):
        return False, 0, f"{case.name}: simplified evaluation diverged from raw: {simp}"
    changed = simp.get("changed")
    if not isinstance(changed, bool):
        return False, 0, f"{case.name}: missing boolean `simplified.changed`: {simp}"
    simp_bag = bag_from_json_rows(simp["rows"], col_types)
    if simp_bag != lean_bag:
        return False, 0, f"{case.name}: simplified bag != raw bag"

    equijoins = out.get("equijoinSizes", [])
    for ej in equijoins:
        if not ej.get("matchesJoinRows"):
            return changed, len(equijoins), f"{case.name}: joinSize mismatch: {ej}"

    try:
        sqlite_raw = execute_sqlite(case.spec)
        sqlite_raw_bag = bag_from_sqlite_rows(sqlite_raw, col_types)
    except Exception as exc:  # noqa: BLE001
        return changed, len(equijoins), f"{case.name}: SQLite raw execution error: {exc}"

    if lean_bag != sqlite_raw_bag:
        only_lean = lean_bag - sqlite_raw_bag
        only_sqlite = sqlite_raw_bag - lean_bag
        sql, _ = query_to_sql(case.spec["query"], {t["name"]: t for t in case.spec["tables"]})
        return (
            changed,
            len(equijoins),
            f"{case.name}: BAG MISMATCH (Cslib.SQL vs SQLite)!\n"
            f"  SQL: {sql}\n"
            f"  only in Cslib.SQL: {dict(only_lean)}\n"
            f"  only in SQLite:    {dict(only_sqlite)}",
        )

    try:
        sqlite_simp = execute_sqlite(case.spec, query_override=simp["ast"])
        sqlite_simp_bag = bag_from_sqlite_rows(sqlite_simp, col_types)
    except Exception as exc:  # noqa: BLE001
        return changed, len(equijoins), f"{case.name}: SQLite simplified execution error: {exc}"

    if lean_bag != sqlite_simp_bag:
        return (
            changed,
            len(equijoins),
            f"{case.name}: BAG MISMATCH on simplified query AST in SQLite!",
        )

    return changed, len(equijoins), None


def run_suite(
    sql_eval_bin: Path,
    *,
    random_count: int = 300,
    seed: int = 42,
    use_batch: bool = True,
) -> SuiteReport:
    start = time.monotonic()
    report = SuiteReport()

    cur = curated_cases()
    rnd = generate_random_cases(random_count, seed)
    all_cases = cur + rnd
    report.curated_diff = len(cur)
    report.random_diff = len(rnd)
    report.total_diff = len(all_cases)

    if use_batch and all_cases:
        evals = invoke_sql_eval_batch(sql_eval_bin, [c.spec for c in all_cases])
    else:
        evals = [invoke_sql_eval(sql_eval_bin, c.spec)[:2] for c in all_cases]

    for case, (code, out) in zip(all_cases, evals):
        rewritten, n_eq, err = verify_one_result(case, code, out)
        if rewritten:
            report.simplifier_rewrites += 1
        report.equijoin_checks += n_eq
        if err is not None:
            report.failures.append(err)

    for bc in boundary_cases():
        report.boundary_checks += 1
        code, out, stderr = invoke_sql_eval(
            sql_eval_bin, bc.spec, allow_ill_typed=bc.allow_ill_typed
        )
        if code != bc.expect_code:
            report.failures.append(
                f"boundary/{bc.name}: exit {code} != {bc.expect_code} "
                f"(out={out}, err={stderr.strip()})"
            )
            continue
        if bc.expect_status and out.get("status") != bc.expect_status:
            report.failures.append(
                f"boundary/{bc.name}: status {out.get('status')!r} != {bc.expect_status!r}"
            )
        if bc.expect_error and out.get("error") != bc.expect_error:
            report.failures.append(
                f"boundary/{bc.name}: error {out.get('error')!r} != {bc.expect_error!r}"
            )
        if bc.expect_row_count is not None and out.get("rowCount") != bc.expect_row_count:
            report.failures.append(
                f"boundary/{bc.name}: rowCount {out.get('rowCount')!r} != {bc.expect_row_count!r}"
            )
        if bc.expect_value is not _UNSET and (
            "value" not in out or out["value"] != bc.expect_value
            or type(out["value"]) is not type(bc.expect_value)
        ):
            report.failures.append(
                f"boundary/{bc.name}: value {out.get('value')!r} != {bc.expect_value!r}"
            )
        simp = out.get("simplified")
        if simp is not None and not simp.get("matchesRaw", False):
            report.failures.append(f"boundary/{bc.name}: simplifier changed evaluation: {out}")
        if bc.sqlite_sql is not None and bc.expect_sqlite_rows is not None:
            conn = sqlite3.connect(":memory:")
            try:
                got = conn.execute(bc.sqlite_sql).fetchall()
            finally:
                conn.close()
            if got != bc.expect_sqlite_rows:
                report.failures.append(
                    f"boundary/{bc.name}: SQLite gave {got!r}, expected {bc.expect_sqlite_rows!r}"
                )

    report.elapsed_s = time.monotonic() - start
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Differential test Cslib.SQL (`sql_eval`) against SQLite (`sqlite3`)."
    )
    parser.add_argument(
        "--sql-eval",
        type=Path,
        default=DEFAULT_SQL_EVAL,
        help=f"path to compiled sql_eval binary (default: {DEFAULT_SQL_EVAL.relative_to(ROOT)})",
    )
    parser.add_argument(
        "--cases",
        type=int,
        default=300,
        help="number of seeded random queries in addition to the curated corpus (default: 300)",
    )
    parser.add_argument("--seed", type=int, default=42, help="PRNG seed (default: 42)")
    parser.add_argument(
        "--no-batch",
        action="store_true",
        help="invoke `sql_eval` as a separate process per test case instead of `--batch`",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON summary")
    args = parser.parse_args(argv)

    if not args.sql_eval.is_file():
        print(
            f"diff_test_sql: binary not found at {args.sql_eval}; run `lake build sql_eval` first",
            file=sys.stderr,
        )
        return 2

    report = run_suite(
        args.sql_eval,
        random_count=args.cases,
        seed=args.seed,
        use_batch=not args.no_batch,
    )

    if args.json:
        print(
            json.dumps(
                {
                    "status": "ok" if report.ok else "failed",
                    "sqliteVersion": sqlite3.sqlite_version,
                    "seed": args.seed,
                    "curatedCases": report.curated_diff,
                    "randomCases": report.random_diff,
                    "totalDiffCases": report.total_diff,
                    "simplifierRewrites": report.simplifier_rewrites,
                    "equijoinSizeChecks": report.equijoin_checks,
                    "boundaryChecks": report.boundary_checks,
                    "elapsedSeconds": round(report.elapsed_s, 3),
                    "failures": report.failures,
                },
                indent=2,
            )
        )
    else:
        verdict = "PASS" if report.ok else "FAIL"
        print(
            f"{verdict}: {report.total_diff} differential queries "
            f"({report.curated_diff} curated + {report.random_diff} random, seed={args.seed}) "
            f"matched SQLite {sqlite3.sqlite_version} (bag + NULL + type exact); "
            f"{report.simplifier_rewrites} queries rewritten by Query.simplify (all exact); "
            f"{report.equijoin_checks} Cslib.Streaming.joinSize checks matched; "
            f"{report.boundary_checks} model-boundary checks passed "
            f"in {report.elapsed_s:.2f}s"
        )
        for failure in report.failures:
            print(f"  FAIL: {failure}", file=sys.stderr)

    return 0 if report.ok else 1


if __name__ == "__main__":
    sys.exit(main())

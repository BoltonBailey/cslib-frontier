# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Textbook coverage: source-pinned audits under `results/`, by book, kind, and git history."""

from __future__ import annotations

import datetime as dt
from collections import Counter

import matplotlib.dates as mdates
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
import numpy as np

import audits
import history as h
import style as s

BOOKS = [(b.path, b.title) for b in audits.BOOKS]
CLASSES = audits.CLASSES
KINDS = audits.KINDS
classify = audits.classify


def parse(text: str) -> list[tuple[int | str, str]]:
    """(chapter, class) for every audited item; an item recorded twice keeps its last row."""
    return [(r.chapter, r.cls) for r in audits.parse(text)]


def _class_palette(T: s.Theme) -> dict[str, str]:
    not_reusable = "#636e7c" if T.name == "dark" else "#7d8896"
    return {
        "Covered": T.series[0],
        "Covered, source corrected": T.series[2],
        "Partial": T.series[3],
        "Source issue": T.series[7],
        "Not located": T.neutral,
        "Not reusable": not_reusable,
        "Other": T.other,
    }


def _book_history(H: h.History, book: audits.Book) -> tuple[list[dt.datetime], list[int]]:
    pts = audits.covered_history(H.repo, book)
    dates = [dt.datetime.fromtimestamp(ct, dt.timezone.utc) for ct, _ in pts]
    covered = [n for _, n in pts]
    if dates and H.commits:
        end_dt = dt.datetime.fromtimestamp(H.commits[-1].time, dt.timezone.utc)
        if end_dt >= dates[-1]:
            dates.append(end_dt)
            covered.append(covered[-1])
    return dates, covered


def _fmt_pct(val: float | None) -> str:
    return "—" if val is None else f"{val:.1f}%"


def _fmt_pct_short(val: float | None) -> str:
    return "—" if val is None else f"{val:.0f}%"


def coverage(H: h.History, out):
    """Multi-book textbook coverage by formalizable share, item kind, non-reusable fraction, and history."""
    T = s.theme()
    colors = _class_palette(T)
    avail = audits.available_books(H.repo)
    rows_by_book = audits.load(H.repo)

    csv_rows: list[list] = []
    book_stats: list[tuple[audits.Book, dict]] = []
    all_rows: list[audits.Row] = []
    for book in avail:
        brows = rows_by_book.get(book.key, [])
        all_rows.extend(brows)
        book_stats.append((book, audits.summarize(brows)))
        grouped = Counter((r.chapter, r.kind, r.cls) for r in brows)
        for (ch, kind, cls), count in sorted(
            grouped.items(),
            key=lambda kv: (
                audits.chapter_sort_key(kv[0][0]),
                KINDS.index(kv[0][1]) if kv[0][1] in KINDS else len(KINDS),
                CLASSES.index(kv[0][2]) if kv[0][2] in CLASSES else len(CLASSES),
            ),
        ):
            csv_rows.append([book.title, str(ch), kind, cls, count])

    n_books = len(book_stats)
    fig_h = max(9.9, 6.1 + 0.62 * max(n_books, 2))
    fig = plt.figure(figsize=(15.0, fig_h))

    # Proportional vertical layout: header + legend at top, dynamic top row for N books,
    # fixed bottom row for aggregate per-kind breakdown + coverage-over-time trend.
    header_frac = 1.98 / fig_h
    bottom_h = 3.2 / fig_h
    gap_v = 0.85 / fig_h
    bottom_y = 0.62 / fig_h
    top_y = bottom_y + bottom_h + gap_v
    top_h = max(0.18, 1.0 - header_frac - top_y)

    # ---- Top-left: per-book 100%-stacked horizontal bars -------------------------------------
    ax_books = fig.add_axes([0.15, top_y, 0.36, top_h])
    ax_mat = fig.add_axes([0.72, top_y, 0.26, top_h])

    if n_books == 0:
        for ax in (ax_books, ax_mat):
            ax.text(0.5, 0.5, "No textbook audits found under results/", ha="center", va="center",
                    color=T.ink2, transform=ax.transAxes)
            ax.set_axis_off()
    else:
        ys = np.arange(n_books)[::-1]
        bar_h = 0.62
        for row_idx, (book, st) in enumerate(book_stats):
            y = ys[row_idx]
            sm = st["summary"]
            tot = sm["total"]
            left = 0.0
            if tot > 0:
                for cl in CLASSES:
                    cnt = sm["counts"][cl]
                    if not cnt:
                        continue
                    w = 100.0 * cnt / tot
                    hatch = "////" if cl == "Not reusable" else None
                    edge = T.surface if cl != "Not reusable" else T.ink2
                    ax_books.barh(
                        y, w, left=left, height=bar_h, color=colors[cl],
                        edgecolor=edge, linewidth=0.8, hatch=hatch,
                    )
                    left += w
            # Headline right-hand annotation: % of formalizable + C/F + Not reusable %
            form_txt = _fmt_pct(sm["covered_of_formalizable_pct"])
            nr_txt = f"{sm['not_reusable_pct']:.0f}% NR" if sm["not_reusable_pct"] else "0% NR"
            ann = f" {form_txt} form. ({sm['covered']}/{sm['formalizable']}) · {nr_txt}"
            ax_books.text(101.0, y, ann, va="center", ha="left", fontsize=9.2, color=T.ink)

        ax_books.set_yticks(ys, [b.short_title for b, _ in book_stats], fontsize=10)
        ax_books.set_xlim(0, 100)
        ax_books.set_ylim(-0.65, n_books - 0.35)
        ax_books.set_xticks([0, 25, 50, 75, 100])
        ax_books.set_xticklabels(["0%", "25%", "50%", "75%", "100%"], fontsize=9)
        ax_books.set_xlabel("Share of all audited items (100% stacked)", fontsize=9.5)
        ax_books.set_title(
            f"Coverage across {n_books} audited textbook{'s' if n_books != 1 else ''}",
            loc="left", fontsize=11.5, fontweight="bold", pad=8,
        )
        s.clean_axes(ax_books, grid_axis="x")

        # ---- Top-right: per-book x per-kind formalizable coverage % matrix -------------------
        cmap = s.sequential_cmap(T)
        kind_short = ["Def", "Thm", "Lem", "Ex"]
        for row_idx, (_, st) in enumerate(book_stats):
            y = ys[row_idx]
            for col_idx, k in enumerate(KINDS):
                ks = st["by_kind"][k]
                pct = ks["covered_of_formalizable_pct"]
                if pct is None:
                    face = T.grid
                    txt_color = T.muted
                    lbl = "—"
                else:
                    norm = min(1.0, max(0.0, pct / 100.0))
                    # Keep tiles crisp and high-contrast on both light and dark surfaces.
                    face = cmap(0.12 + 0.72 * norm)
                    if T.name == "light":
                        txt_color = "#ffffff" if norm >= 0.45 else "#0b0b0b"
                    else:
                        txt_color = "#0b0b0b" if norm >= 0.68 else "#ffffff"
                    lbl = _fmt_pct_short(pct)
                rect = mpatches.FancyBboxPatch(
                    (col_idx - 0.44, y - bar_h / 2), 0.88, bar_h,
                    boxstyle="round,pad=0.02,rounding_size=0.08",
                    facecolor=face, edgecolor=T.surface, linewidth=1.0,
                )
                ax_mat.add_patch(rect)
                sub = f"\n{ks['covered']}/{ks['formalizable']}" if ks["formalizable"] > 0 else ""
                ax_mat.text(
                    col_idx, y, lbl + sub, ha="center", va="center",
                    fontsize=8.3 if sub else 9.0, fontweight="bold" if pct is not None else "normal",
                    color=txt_color, linespacing=1.05,
                )
        ax_mat.set_xlim(-0.55, len(KINDS) - 0.45)
        ax_mat.set_ylim(-0.65, n_books - 0.35)
        ax_mat.set_xticks(range(len(KINDS)), kind_short, fontsize=9.5)
        ax_mat.xaxis.tick_top()
        ax_mat.set_yticks([])
        for side in ("top", "right", "bottom", "left"):
            ax_mat.spines[side].set_visible(False)
        ax_mat.set_title("Covered % by kind (of formalizable)", loc="left", fontsize=10.5, pad=24)

    # ---- Bottom-left: aggregate 4-kind breakdown across all books ----------------------------
    ax_kind = fig.add_axes([0.10, bottom_y, 0.37, bottom_h])
    agg = audits.summarize(all_rows)
    ky = np.arange(len(KINDS))[::-1]
    for idx, k in enumerate(KINDS):
        y = ky[idx]
        ks = agg["by_kind"][k]
        tot = ks["total"]
        left = 0.0
        if tot > 0:
            for cl in CLASSES:
                cnt = ks["counts"][cl]
                if not cnt:
                    continue
                w = 100.0 * cnt / tot
                hatch = "////" if cl == "Not reusable" else None
                edge = T.surface if cl != "Not reusable" else T.ink2
                ax_kind.barh(
                    y, w, left=left, height=0.58, color=colors[cl],
                    edgecolor=edge, linewidth=0.8, hatch=hatch,
                )
                left += w
            nr_part = f" · {ks['not_reusable_pct']:.0f}% NR" if ks["not_reusable"] else ""
            ann = f" {_fmt_pct(ks['covered_of_formalizable_pct'])} ({ks['covered']}/{ks['formalizable']}){nr_part}"
        else:
            ax_kind.barh(y, 100.0, left=0.0, height=0.58, color=T.grid, edgecolor=T.surface)
            ann = " 0 audited"
        ax_kind.text(101.5, y, ann, va="center", ha="left", fontsize=9.0, color=T.ink)
    ax_kind.set_yticks(ky, KINDS, fontsize=10)
    ax_kind.set_xlim(0, 100)
    ax_kind.set_ylim(-0.6, len(KINDS) - 0.4)
    ax_kind.set_xticks([0, 25, 50, 75, 100])
    ax_kind.set_xticklabels(["0%", "25%", "50%", "75%", "100%"], fontsize=9)
    ax_kind.set_xlabel("Share of audited items by kind", fontsize=9.5)
    ax_kind.set_title("All books combined, by item kind", loc="left", fontsize=11, fontweight="bold")
    s.clean_axes(ax_kind, grid_axis="x")

    # ---- Bottom-right: covered items over git history ----------------------------------------
    ax_hist = fig.add_axes([0.62, bottom_y, 0.36, bottom_h])
    series_list = []
    for idx, (book, _) in enumerate(book_stats):
        dts, covs = _book_history(H, book)
        if dts:
            series_list.append((book, dts, covs))
    # Sort by latest covered count so top books get distinct primary series colors.
    series_list.sort(key=lambda item: -(item[2][-1] if item[2] else 0))
    if series_list:
        plotted = series_list[:8]
        for idx, (book, dts, covs) in enumerate(plotted):
            col = T.series[idx % len(T.series)]
            ax_hist.step(dts, covs, where="post", color=col, linewidth=2.0, label=book.short_title)
        all_dts = [d for _, dts, _ in plotted for d in dts]
        span_days = max(1, (max(all_dts) - min(all_dts)).days)
        interval = max(1, span_days // 5)
        ax_hist.xaxis.set_major_locator(mdates.DayLocator(interval=interval))
        ax_hist.xaxis.set_major_formatter(mdates.DateFormatter("%b %-d"))
        ax_hist.yaxis.set_major_locator(MaxNLocator(integer=True))
        ax_hist.set_ylabel("Covered items", fontsize=9.5)
        ax_hist.legend(loc="upper left", fontsize=8.5, frameon=False, ncol=min(2, len(plotted)))
    else:
        ax_hist.text(0.5, 0.5, "No audit git history available", ha="center", va="center",
                     color=T.ink2, transform=ax_hist.transAxes)
    ax_hist.set_title("Covered items over time", loc="left", fontsize=11, fontweight="bold")
    s.clean_axes(ax_hist, grid_axis="y")

    # ---- Shared disposition legend + figure titles -------------------------------------------
    legend_handles = []
    for cl in CLASSES:
        hatch = "////" if cl == "Not reusable" else None
        edge = T.ink2 if cl == "Not reusable" else T.surface
        legend_handles.append(
            mpatches.Patch(facecolor=colors[cl], edgecolor=edge, hatch=hatch, label=cl)
        )
    fig.legend(
        handles=legend_handles,
        loc="upper left",
        bbox_to_anchor=(0.012, 1.0 - 0.88 / fig_h),
        ncols=len(CLASSES),
        frameon=False,
        fontsize=9.2,
        handlelength=1.4,
        columnspacing=1.1,
    )

    overall = agg["summary"]
    headline = (
        f"{overall['covered']} of {overall['formalizable']} formalizable items covered "
        f"({_fmt_pct(overall['covered_of_formalizable_pct'])}) · "
        f"{overall['not_reusable']} not reusable ({_fmt_pct(overall['not_reusable_pct'])}) "
        f"across {n_books} textbook{'s' if n_books != 1 else ''}"
    )
    fig.suptitle(
        "Textbook coverage", x=0.012, y=1.0 - 0.14 / fig_h, ha="left", va="top",
        fontsize=16, fontweight="bold", color=T.ink,
    )
    fig.text(
        0.012, 1.0 - 0.50 / fig_h,
        f"{headline} · hatched slate marks items explicitly classified as Not reusable",
        fontsize=10.2, color=T.ink2, va="top",
    )

    csv_path = s.write_csv(
        out,
        "textbook-coverage",
        ["book", "chapter", "kind", "disposition", "results"],
        csv_rows,
    )
    return s.save(fig, out, "textbook-coverage") + [csv_path]

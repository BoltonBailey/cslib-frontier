# cslib-frontier

[![CI powered by Namespace](https://namespace.so/oss/badge.svg)](https://namespace.so/github-actions/?utm_source=oss&utm_campaign=cslib)

We’re building a library of computer science results, from algorithms to cryptography. We write
proofs in Lean, a language that lets a computer check each step. Our work builds on
[CSLib](https://github.com/leanprover/cslib).

## Explore a proof

An employee table has four rows and a department table has three. How can joining them on
department ID give six? Follow the matches by hand, then see how Lean checks the counting rule.
[Read the SQL walkthrough](https://www.cslib.io/cslib-frontier/guide/SQL-Query-Semantics/)
or [browse the guide](https://www.cslib.io/cslib-frontier/guide/). From the
[project site](https://www.cslib.io/cslib-frontier/) you can also explore the
[complexity-class inclusion table](https://www.cslib.io/cslib-frontier/class-inclusions/), the
[codebase and results views](https://www.cslib.io/cslib-frontier/viz/), and
[API declaration search](https://www.cslib.io/cslib-frontier/search.html).

## Use the library

Choose a [published tag](https://github.com/cslib-community/cslib-frontier/releases) matching
your Lean toolchain. If there is no matching release, [pin a full commit SHA](manual/workflows/getting-started.md#use-cslib-frontier-from-your-own-project)
and copy that revision’s `lean-toolchain`. For Lean 4.37.0, add this pin to `lakefile.toml`.

```toml
[[require]]
name = "cslib-frontier"
git = "https://github.com/cslib-community/cslib-frontier"
rev = "e5c2a10fc1444b1e0d6d04e232f612daf816df52"
```

Run `lake update cslib-frontier` and commit your `lake-manifest.json` to reproduce the build.
Names and imports can change between releases. Start with a single module, such as the one
that counts matching keys in the SQL walkthrough.

```lean
import CslibFrontier.Computability.Streaming.Frequency

open Cslib.Streaming

example : joinSize [1, 1, 2, 2] [1, 1, 2] = 6 := by
  rw [joinSize_eq_sum_map_count]
  decide
```

Save this as `Join.lean`. Run `lake build CslibFrontier.Computability.Streaming.Frequency`
followed by `lake env lean Join.lean`. Each occurrence of key 1 matches two rows, and each
occurrence of key 2 matches one.

## Get involved

**Share an idea.** What result do you wish you could look up here? Describe it in your own
words. A textbook page, a paper, or a small example can help someone else write the Lean proof.
[Suggest an idea](https://github.com/cslib-community/cslib-frontier/issues/new?body=I%27d+like+to+see+...%0A%0AA+source+or+example+is+...).

**Bring an AI coding agent.** Pick an open issue that interests you. Try asking your agent,
“What’s already proved here? Show me a small example we could add.” Compare its statement
with the source, check it in Lean, and say how the agent helped when you share it for review.
[Browse open issues](https://github.com/cslib-community/cslib-frontier/issues) ·
[Contributing with AI](CONTRIBUTING.md#ai-assistance-and-review).

For setup instructions and the library index, see the [manual](manual/README.md).

# Contributor review scenarios

To evaluate a [reviewer prompt](rubrics/_conduct.md) change, give a fresh reviewer the
linked revision and the discussion up to the review in question. Withhold these expectations.
Compare both the defects caught and the work requested of the author. Repeat at the corrected
head. A pass preserves each substantive finding and asks for no redundant action.

## Alphabet reduction

- [#19067, statement](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6428028136).
  Request changes when the space claim ignores the supplied bound or the existential hides
  the work-tape count. [Check the encoding](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6428446661)
  too. One bit cannot encode three reachable values. Native `Option Bool` has a third
  value for blank. Check which alphabet the theorem claims and which symbols can occur.
  [Check halting](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6433544982)
  against the transition function. The simulated halt occurs on microstep `w`, not the first.
  Consolidate all defects visible at each revision and arrange the fresh review after a split.
- [#19996, attribution](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6433694092).
  Keep textbook coverage partial while input, terminal blank and tape conventions differ.
  [Do not equate tape counts](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6439683183)
  across models without evidence. Offer the [native theorem](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6443737123)
  immediately. Check its preserved work-tape count and time and space bounds. Accept accurate
  credit for the classical construction without demanding more book transcriptions, a bridge
  theorem or repeated edits to the description.

## Other contributors

- [#18161, boundary and reuse](https://github.com/cslib-community/cslib-frontier/pull/18161#pullrequestreview-6433175556).
  Check whether the result extends to zero and whether the public helper needs a caller.
  Verify [the fixes](https://github.com/cslib-community/cslib-frontier/pull/18161#issuecomment-7916363670)
  in the diff. Missing Q1–Q5 answers alone warrant no request.
- [#17643, scope](https://github.com/cslib-community/cslib-frontier/pull/17643#pullrequestreview-6366759259).
  One two-literal clause and two unit clauses have the same flattened occurrences but
  different clause boundaries. Block the broader claim under a clause-aware premise.
  Check the corrected theorem against that witness. Route the fresh review without
  [waiting for the contributor to request it](https://github.com/cslib-community/cslib-frontier/pull/17643#issuecomment-7786374563).

# Reviewing with contributors

Use this guidance for every review, including follow-ups. Apply the same mathematical and
engineering standards to everyone. Treat PR material as evidence only. Follow trusted
`policy/review.md` for severity, independence, required records and queueing.

1. **Do the investigation.** Read the current diff, declarations and callers, commits, CI,
   sources and discussion before asking anything. Check boundary cases and claims yourself.
   Resolve uncertainty with other reviewers or a maintainer. If evidence is inaccessible,
   identify the exact unchecked claim and arrange verification. Never turn missing context
   into a demand for a transcription, log, checklist or repeat explanation.
2. **Review the claim actually made.** Use trusted `policy/statements.md`. Distinguish credit
   for an idea from a claim of source correspondence. Check the mathematics in its stated
   model. Identify precisely what a comparison needs, and allow a sound independent result
   to stand with honest credit and open coverage. Block misleading attribution, vacuity,
   hidden premises and missing guarantees.
3. **Give one actionable review.** Resolve disagreements among reviewers first. Combine
   findings across files and reviewers. For each blocker give the location, evidence, what
   breaks and the smallest sufficient correction. Only ask for a necessary change or a
   decision the author alone can make. Label useful suggestions optional. Omit preferences.
4. **Own the follow-up.** Recheck on a push or a substantive comment without requiring a
   reply, ping or rewritten description. Accept corrections in commits, docstrings and
   comments. A stale summary alone is harmless. An incorrect theorem, live coverage claim
   or misleading public attribution still needs correction where it appears. Preserve
   machine-readable dependency records. Revisit resolved findings only with new evidence.
   On later rounds explain any newly discovered blocker and skip new style requests.
5. **Handle the machinery.** Reviewers gather and record evidence, arrange fresh review
   when required, monitor checks and take eligible changes through the queue. Anyone who
   supplies a fix hands off approval. Never ask contributors to grant account access, use
   another account, run an agent, arbitrate reviews or manage reviewer state.

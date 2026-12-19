#!/usr/bin/env bash
# Resolve the same comparison commit for every check in a shallow Actions job.
set -euo pipefail
base=${RECORDED_BASE:-}
case "$GITHUB_EVENT_NAME" in
  pull_request)
    # Read the raw header even at a shallow boundary. A PR event can name an older tip.
    parent=$(git cat-file commit HEAD | sed -n '1,/^$/s/^parent //p' | sed -n '1p')
    base=${parent:-$base} ;;
  merge_group) ;;  # A group's first parent can be another entry in the batch.
  push|workflow_dispatch) exit 0 ;;
  *) echo "Unknown comparison event: $GITHUB_EVENT_NAME" >&2; exit 1 ;;
esac
[[ "$base" =~ ^[0-9a-f]{40}$ ]] || { echo "Missing or invalid comparison SHA" >&2; exit 1; }
# Print the requested SHA even on fetch failure for the incomplete advisory report.
echo "$base"
if [[ $(git cat-file -t "$base" 2>/dev/null) != commit ]]; then
  git fetch --no-tags --depth=1 origin "$base" >&2
  [[ $(git cat-file -t "$base") == commit ]]
fi

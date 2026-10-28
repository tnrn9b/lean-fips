#!/bin/zsh
# Build watcher for go-fips140-lean.
# Run this in your Mac terminal (zsh). It lets a remote tool — working through the
# mounted connected folder — request lake builds and commands on this host and
# read the results, without you having to run each one.
#
# Protocol (paths relative to repo root):
#   .build/request   the tool writes this to ask for a run (first line = spec)
#   .build/log       full stdout+stderr of the most recent run
#   .build/done      written when a run finishes; contains the exit code
#
# Request first line:
#   (empty)          -> `lake build` at repo root
#   sh <command>     -> run <command> under zsh from the repo root, e.g.
#                       sh lake env lean Probe.lean
#                       sh lake exe cache get
#
# The tool removes `done` before writing `request`, then polls for `done`.
#
# Usage:  tools/build-watcher.sh        (Ctrl-C to stop)
set -u
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
mkdir -p .build

# elan is not always on a non-interactive PATH; make sure lake resolves.
export PATH="$HOME/.elan/bin:$PATH"

echo "build-watcher: watching $ROOT/.build/request (Ctrl-C to stop)"
while true; do
  if [[ -f .build/request ]]; then
    req="$(head -n 1 .build/request)"
    rm -f .build/request .build/done
    if [[ "$req" == sh\ * ]]; then cmd="${req#sh }"; else cmd="lake build"; fi
    echo "build-watcher: $(date '+%H:%M:%S') running: $cmd"
    ( cd "$ROOT" && zsh -c "$cmd" ) > .build/log 2>&1
    code=$?
    echo "$code" > .build/done
    echo "build-watcher: $(date '+%H:%M:%S') done, exit $code"
  fi
  sleep 2
done

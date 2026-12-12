#!/bin/sh
# Run in the repeated directory with Lake for the pinned Mathlib project.
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
dest=$(mktemp -d)
export LEAN_PATH="$dest:$LEAN_PATH"
for mod in Candidate Square Cofactor Repeated; do
  lean -j 1 -o "$dest/$mod.olean" "$mod.lean"
done
for file in Repeated[0-9]*.lean; do
  lean -j 1 -o "$dest/${file%.lean}.olean" "$file" > "$dest/$file.log" || { tail -50 "$dest/$file.log"; exit 1; }
  echo "$file checked"
done
lean -j 1 RepeatedComplete.lean

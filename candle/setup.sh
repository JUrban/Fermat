#!/bin/sh
# candle/setup.sh CANDLE_ROOT: make this repository visible from the Candle root, whose needs and loads look
# for files relative to the current directory only (HOL Light looks in the current directory and then in its
# own).  Creates there
#   fm                               -> this repository
#   FLT/, Elliptic/, Algebra/, Modular/   directories of symlinks to this repository's files, except that each
#                                    file that has a Candle version candle/<dir>/<file> (see candle/REPORT.md)
#                                    is linked in place of the original
#   Library/, ANT/, Multivariate/, 100/   symlinks to this repository's files in these directories, which are
#                                    also HOL Light's (no name is in both; the script checks), listed in
#                                    .fermat_candle_links so that the next run can remove them
# The originals are not changed, and still load in HOL Light.
set -eu
[ $# -eq 1 ] || { echo "usage: $0 CANDLE_ROOT" >&2; exit 2; }
C=$(cd "$1" && pwd)
P=$(cd "$(dirname "$0")/.." && pwd)
[ -f "$C/candle.sh" ] || { echo "$C does not look like a Candle root (no candle.sh)" >&2; exit 2; }
src() { if [ -f "$P/candle/$1" ]; then echo "$P/candle/$1"; else echo "$P/$1"; fi; }

# The links of the last run
if [ -f "$C/.fermat_candle_links" ]; then
  while read -r l; do
    if [ -L "$C/$l" ]; then rm "$C/$l"; fi
  done < "$C/.fermat_candle_links"
  rm "$C/.fermat_candle_links"
fi
if [ -e "$C/fm" ] || [ -L "$C/fm" ]; then
  [ -L "$C/fm" ] || { echo "$C/fm exists and is not a symlink" >&2; exit 2; }
  rm "$C/fm"
fi
ln -s "$P" "$C/fm"

for d in FLT Elliptic Algebra Modular; do
  if [ -e "$C/$d" ] || [ -L "$C/$d" ]; then
    [ -f "$C/$d/.fermat_candle" ] || { echo "$C/$d exists and was not made by this script" >&2; exit 2; }
    rm -r "$C/$d"
  fi
  mkdir "$C/$d"
  touch "$C/$d/.fermat_candle"
  for f in "$P/$d"/*.ml; do
    b=$(basename "$f")
    ln -s "$(src "$d/$b")" "$C/$d/$b"
  done
  echo "$d/: $(ls "$P/$d"/*.ml | wc -l) files, $(ls "$P/candle/$d"/*.ml 2>/dev/null | wc -l) of them from candle/$d/"
done

: > "$C/.fermat_candle_links"
for d in Library ANT Multivariate 100; do
  [ -d "$C/$d" ] || { echo "$C/$d: no such directory" >&2; exit 2; }
  n=0
  for f in "$P/$d"/*.ml; do
    b=$(basename "$f")
    if [ -e "$C/$d/$b" ] || [ -L "$C/$d/$b" ]; then
      echo "$C/$d/$b exists: a file of this repository would hide one of HOL Light" >&2; exit 2
    fi
    ln -s "$(src "$d/$b")" "$C/$d/$b"
    echo "$d/$b" >> "$C/.fermat_candle_links"
    n=$((n + 1))
  done
  echo "$d/: $n files linked, $(ls "$P/candle/$d"/*.ml 2>/dev/null | wc -l) of them from candle/$d/"
done

# Every Candle version must replace a file of the same name
for f in $(cd "$P/candle" && ls */*.ml 2>/dev/null); do
  case "$f" in tools/*) continue;; esac
  [ -f "$P/$f" ] || { echo "candle/$f has no namesake $f" >&2; exit 2; }
done

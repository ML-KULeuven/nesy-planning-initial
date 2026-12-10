#!/usr/bin/env bash
# Build Probabilistic-FF and its Cachet model counter (macOS, Apple clang).
# Writes only inside this directory. See PORTING.md for the patches.
set -euo pipefail
cd "$(dirname "$0")"

for t in clang++ make flex bison; do
  command -v "$t" >/dev/null || { echo "missing: $t  (run: xcode-select --install)"; exit 1; }
done

# Cachet: libsat.a is linked into ff; the cachet binary is called by ff at run
# time through $PFF_CACHET (see PORTING.md, "release patch").
CACHET_CXXFLAGS="-O2 -DNDEBUG -w -std=gnu++98 -include cstring -include cstdlib -include cstdio"
( cd Cachet-1.21-wmc && rm -f ./*.o libsat.a cachet \
  && make libsat.a cachet MFLAGS= CFLAGS="$CACHET_CXXFLAGS" >/dev/null )

make >/dev/null
echo "built: $PWD/ff and $PWD/Cachet-1.21-wmc/cachet"

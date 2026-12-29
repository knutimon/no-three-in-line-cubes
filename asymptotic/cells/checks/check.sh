#!/bin/sh
# Run from anywhere with Python 3.9+ and a POSIX shell.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
python3 celler.py
python3 celler36.py
python3 decode.py 20 4
python3 decode.py 36 8
mkdir -p generated
python3 generators/encode.py
python3 generators/shape_make.py
python3 generators/shape_proof.py
for name in Data20 Data36 TileOffsets TileShapes; do
    cmp "generated/$name.lean" "../lean/$name.lean"
    printf '%s\n' "$name.lean reproduced byte for byte"
done

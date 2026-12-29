#!/bin/sh
# Run from the assembled project directory after the build.
set -eu
export LEAN_NUM_THREADS=1
for mod in CubeDensity Regions Bonus Normal QuarterGain Combine Patch Volumes Limit CubeBound; do
    lake env leanchecker -v "$mod"
    echo "$mod OK"
done

#!/bin/bash
# Usage: bench/bench_all.sh <project-root> <out-prefix> [t1-reps] [cancel-reps] [cancel-Ns] [extra gen.py args...]
# Generates and runs the Table-1 and synthetic cancellation benchmarks.
set -e
ROOT=$(cd "$1" && pwd); OUT=$2; R1=${3:-5}; R2=${4:-3}; NS=${5:-100,200,300,400,500,600,700,800}; shift 5 2>/dev/null || shift $#
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$ROOT/bench"
python3 "$HERE/gen.py" "$ROOT" --cancel "$NS" "$@" > /dev/null
python3 "$HERE/run.py" "$ROOT" "$R1" T1_BiLinInterp T1_Misc T1_array_findi --out "${OUT}_table1.json"
CS=$(echo "$NS" | tr ',' '\n' | sed 's/^/C_/' | tr '\n' ' ')
python3 "$HERE/run.py" "$ROOT" "$R2" $CS --out "${OUT}_cancel.json"

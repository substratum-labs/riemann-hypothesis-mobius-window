#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: %s OUTPUT_DIRECTORY\n' "$0" >&2
  exit 2
fi

output=$1
if [[ -e "$output" || -L "$output" ]]; then
  printf 'Choose a new output directory: %s\n' "$output" >&2
  exit 2
fi

mkdir -p "$output/report" "$output/releases/v0.2"
cp .nojekyll index.html "$output/"
cp report/technical-report.html report/technical-report.pdf report/report.css "$output/report/"
cp releases/v0.2/index.html releases/v0.2/history.jsonl "$output/releases/v0.2/"

mkdir -p "$output/releases/v0.3"
cp releases/v0.3/index.html releases/v0.3/history.jsonl releases/v0.3/notes.html "$output/releases/v0.3/"

mkdir -p "$output/releases/v0.4"
cp releases/v0.4/index.html releases/v0.4/history.jsonl releases/v0.4/notes.html "$output/releases/v0.4/"

mkdir -p "$output/releases/v0.5"
cp releases/v0.5/index.html releases/v0.5/history.jsonl releases/v0.5/notes.html "$output/releases/v0.5/"

mkdir -p "$output/releases/v0.6"
cp releases/v0.6/index.html releases/v0.6/history.jsonl releases/v0.6/notes.html "$output/releases/v0.6/"

mkdir -p "$output/releases/v0.7"
cp releases/v0.7/index.html releases/v0.7/history.jsonl releases/v0.7/notes.html "$output/releases/v0.7/"

mkdir -p "$output/releases/v0.8"
cp releases/v0.8/index.html releases/v0.8/history.jsonl releases/v0.8/notes.html "$output/releases/v0.8/"

mkdir -p "$output/releases/v0.9"
cp releases/v0.9/index.html releases/v0.9/history.jsonl releases/v0.9/notes.html "$output/releases/v0.9/"

mkdir -p "$output/releases/v0.10"
cp releases/v0.10/index.html releases/v0.10/history.jsonl releases/v0.10/notes.html "$output/releases/v0.10/"

mkdir -p "$output/releases/v0.11"
cp releases/v0.11/index.html releases/v0.11/history.jsonl releases/v0.11/notes.html "$output/releases/v0.11/"

mkdir -p "$output/releases/v0.12"
cp releases/v0.12/index.html releases/v0.12/history.jsonl releases/v0.12/notes.html "$output/releases/v0.12/"

mkdir -p "$output/releases/v0.13"
cp releases/v0.13/index.html releases/v0.13/history.jsonl releases/v0.13/notes.html "$output/releases/v0.13/"

mkdir -p "$output/releases/v0.14"
cp releases/v0.14/index.html releases/v0.14/history.jsonl releases/v0.14/notes.html "$output/releases/v0.14/"

mkdir -p "$output/releases/v0.15"
cp releases/v0.15/index.html releases/v0.15/history.jsonl releases/v0.15/notes.html "$output/releases/v0.15/"

mkdir -p "$output/releases/v0.16"
cp releases/v0.16/index.html releases/v0.16/history.jsonl releases/v0.16/notes.html "$output/releases/v0.16/"

mkdir -p "$output/releases/v0.17"
cp releases/v0.17/index.html releases/v0.17/history.jsonl releases/v0.17/notes.html "$output/releases/v0.17/"

mkdir -p "$output/releases/v0.18"
cp releases/v0.18/index.html releases/v0.18/history.jsonl releases/v0.18/notes.html "$output/releases/v0.18/"

mkdir -p "$output/releases/v0.19"
cp releases/v0.19/index.html releases/v0.19/history.jsonl releases/v0.19/notes.html "$output/releases/v0.19/"

mkdir -p "$output/releases/v0.20"
cp releases/v0.20/index.html releases/v0.20/history.jsonl releases/v0.20/notes.html "$output/releases/v0.20/"
mkdir -p "$output/releases/v0.21"
cp releases/v0.21/index.html releases/v0.21/history.jsonl releases/v0.21/notes.html "$output/releases/v0.21/"
mkdir -p "$output/releases/v0.22"
cp releases/v0.22/index.html releases/v0.22/history.jsonl releases/v0.22/notes.html "$output/releases/v0.22/"
mkdir -p "$output/releases/v0.23"
cp releases/v0.23/index.html releases/v0.23/history.jsonl releases/v0.23/notes.html "$output/releases/v0.23/"
mkdir -p "$output/releases/v0.24"
cp releases/v0.24/index.html releases/v0.24/history.jsonl releases/v0.24/notes.html "$output/releases/v0.24/"
mkdir -p "$output/releases/v0.25"
cp releases/v0.25/index.html releases/v0.25/history.jsonl releases/v0.25/notes.html "$output/releases/v0.25/"
mkdir -p "$output/releases/v0.26"
cp releases/v0.26/index.html releases/v0.26/history.jsonl releases/v0.26/notes.html "$output/releases/v0.26/"
mkdir -p "$output/releases/v0.27"
cp releases/v0.27/index.html releases/v0.27/history.jsonl releases/v0.27/notes.html "$output/releases/v0.27/"

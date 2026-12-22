#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .lake/reps
while read -r digest filename; do
  path=".lake/reps/$filename"
  if [ ! -s "$path" ]; then
    curl -fsSL --retry 2 "https://www.codetables.de/larsed/vncorbits/vncorbits$filename" -o "$path.tmp"
    mv "$path.tmp" "$path"
  fi
done < graphs.sha256
(cd .lake/reps && shasum -a 256 -c ../../graphs.sha256)
python3 parity_check.py
python3 output_check.py
python3 four_check.py
python3 crosscheck.py
${CXX:-c++} -O3 -DBATCH -std=c++17 -Wall -Wextra scan.cpp -o .lake/scan
mkdir -p .lake/verify
for n in 2 3 4 5 6 7 8 9 10 11 12; do
  echo "Running $((n-1)) inputs"
  if [ "$n" = 12 ]; then
    gzip -dc .lake/reps/12.g6.gz >.lake/verify/12.g6
    .lake/scan --count-four <.lake/verify/12.g6
    .lake/scan <.lake/verify/12.g6 >.lake/verify/12.log
  else
    .lake/scan <".lake/reps/$n.g6" >".lake/verify/$n.log"
  fi
  cat ".lake/verify/$n.log"
done
python3 totals.py .lake/verify

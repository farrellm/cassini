#!/usr/bin/env bash
# Clone the fetched corpora at their pinned commits into corpus/fetched/
# (DESIGN.md §7.8, D26), and extract their sessions. Run from cassini-core/.
# The repository holds only these corpora's case IDs, never their content.
#
#   corpus/fetch.sh [PYTHON]   Mathics3's test suite
#   corpus/fetch.sh --rubi     the Rubi test suite, beyond its vendored part
#
# PYTHON is an interpreter with Mathics3 10.0.1 installed (default: python3);
# it reads Mathics3's test files and normalizes their expected values. The
# Rubi suite needs no extraction: cassini-corpus reads its files (D58).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
fetched="$here/fetched"
mkdir -p "$fetched"

if [ "${1:-}" = "--rubi" ]; then
  # The commit of corpus/vendor/rubi/, whose SOURCE names it: the vendored
  # independent suites and the fetched folders are one suite.
  rubi_commit=32b79cedb8a5a80e82e6db9f67e9cdf88cf11217
  if [ ! -d "$fetched/rubi/.git" ]; then
    git clone --quiet https://github.com/RuleBasedIntegration/MathematicaSyntaxTestSuite "$fetched/rubi"
  fi
  git -C "$fetched/rubi" fetch --quiet
  git -C "$fetched/rubi" checkout --quiet "$rubi_commit"
  exit 0
fi

python=${1:-python3}

# Mathics3's own test suite, at the release whose evaluator the oracle runs.
mathics_commit=f6a987e704313e37b2b46ed4fe0b61aab108b58a # tag 10.0.1
if [ ! -d "$fetched/mathics-core/.git" ]; then
  git clone --quiet https://github.com/Mathics3/mathics-core "$fetched/mathics-core"
fi
git -C "$fetched/mathics-core" fetch --quiet --tags
git -C "$fetched/mathics-core" checkout --quiet "$mathics_commit"
rm -rf "$fetched/mathics"
"$python" -I "$here/tools/extract_mathics_tests.py" "$fetched/mathics-core" "$fetched/mathics"

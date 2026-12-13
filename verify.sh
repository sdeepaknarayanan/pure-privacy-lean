#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

usage() {
  cat <<'EOF'
Usage: ./verify.sh [--audit-only | --stoc1694 | --stoc1694-sos | --all]

Options:
  --audit-only    Run static source hygiene check across all .lean files (no build).
  --stoc1694      Run static check, then build and axiom-audit stoc1694/.
  --stoc1694-sos  Run static check, then build and axiom-audit stoc1694-sos/.
  --all           Run static check, then build and axiom-audit both packages (default).
EOF
}

static_audit() {
  echo "==> Running static hygiene audit on all .lean files..."
  python3 - "$ROOT_DIR" <<'PY'
import os, re, sys

root = sys.argv[1]
forbidden = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"^\s*(?:private\s+|protected\s+)?unsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("skipKernelTC", re.compile(r"\bskipKernelTC\b")),
]

def strip_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if text[i:i+2] == "/-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif text[i:i+2] == "-/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif text[i] == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif text[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            elif text[i] == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if text[i:i+2] == "/-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif text[i:i+2] == "--":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)

hits = []
total_files = 0
for pkg in ("stoc1694", "stoc1694-sos"):
    pkg_dir = os.path.join(root, pkg)
    for dp, dns, fns in os.walk(pkg_dir):
        dns[:] = [d for d in sorted(dns) if d not in (".lake", ".git")]
        for fn in sorted(fns):
            if not fn.endswith(".lean"):
                continue
            total_files += 1
            path = os.path.join(dp, fn)
            rel = os.path.relpath(path, root)
            with open(path, "r", encoding="utf-8") as f:
                cleaned = strip_comments(f.read())
            for lineno, line in enumerate(cleaned.splitlines(), 1):
                for name, pat in forbidden:
                    if pat.search(line):
                        hits.append((rel, lineno, name, line.strip()))

if hits:
    print("FAIL: Found forbidden constructs in Lean sources:", file=sys.stderr)
    for rel, lineno, name, snippet in hits:
        print(f"  {rel}:{lineno} [{name}]: {snippet}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: Scanned {total_files} .lean files; found 0 forbidden constructs.")
PY
}

check_axioms_output() {
  local output="$1"
  local expected_count="$2"
  echo "$output"
  local actual_count
  actual_count=$(printf '%s\n' "$output" | grep -c "depends on axioms:" || true)
  if [[ "$actual_count" -ne "$expected_count" ]]; then
    echo "FAIL: Expected $expected_count axiom reports, got $actual_count." >&2
    exit 1
  fi
  if printf '%s\n' "$output" | grep "depends on axioms:" | grep -vqE '^'\''[^'\'']+'\'' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "FAIL: Unexpected axiom detected!" >&2
    exit 1
  fi
  echo "PASS: All $expected_count declarations depend only on [propext, Classical.choice, Quot.sound]."
}

verify_stoc1694() {
  echo "==> Building and auditing stoc1694..."
  (
    cd "$ROOT_DIR/stoc1694"
    lake exe cache get
    lake build Solutions.KSTheorem81Seven Solutions.KSTheorem82 Solutions.SBMPartialFinal \
               Solutions.Lemma41 Solutions.PrivacyExtension
    out=$(lake env lean --stdin <<'EOF'
import Solutions.KSTheorem81Seven
import Solutions.KSTheorem82
import Solutions.SBMPartialFinal
import Solutions.Lemma41
import Solutions.PrivacyExtension
#print axioms PurePrivacy1694.theorem8_1_seven
#print axioms PurePrivacy1694.theorem8_2
#print axioms PurePrivacy1694.theorem7_1
#print axioms PurePrivacy1694.lemma4_1
#print axioms PurePrivacy1694.lemma4_1_exponential
#print axioms PurePrivacy1694.lemma_5_1
EOF
    )
    check_axioms_output "$out" 6
  )
}

verify_stoc1694_sos() {
  echo "==> Building and auditing stoc1694-sos..."
  (
    cd "$ROOT_DIR/stoc1694-sos"
    lake build MaxCut SparseMean ListDecoding
    out=$(lake env lean --stdin <<'EOF'
import MaxCut.Theorem91
import SparseMean
import ListDecoding.Theorems
#print axioms MaxCut.theorem9_1
#print axioms SparseMean.theorem10_1
#print axioms SparseMean.theorem10_1_bit
#print axioms SparseMean.theorem10_1_bit_publicSketch
#print axioms ListDecoding.theorem11_58
#print axioms ListDecoding.theorem11_6
#print axioms ListDecoding.theorem11_7
#print axioms ListDecoding.corollaryA
#print axioms ListDecoding.corollaryB
#print axioms ListDecoding.corollaryC
#print axioms ListDecoding.corollaryD
EOF
    )
    check_axioms_output "$out" 11
  )
}

MODE="${1:---all}"
case "$MODE" in
  --audit-only)
    static_audit
    ;;
  --stoc1694)
    static_audit
    verify_stoc1694
    ;;
  --stoc1694-sos)
    static_audit
    verify_stoc1694_sos
    ;;
  --all)
    static_audit
    verify_stoc1694
    verify_stoc1694_sos
    ;;
  -h|--help)
    usage
    ;;
  *)
    usage >&2
    exit 1
    ;;
esac

#!/usr/bin/env python3
"""Reject missing audits and any axiom outside Lean's standard logical basis."""

import pathlib
import re
import sys

log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
audit = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
expected = re.findall(r"^#print axioms (\S+)", audit, flags=re.MULTILINE)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in expected:
    match = re.search(
        re.escape("'" + name + "'")
        + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        log,
    )
    if not match:
        raise SystemExit(f"Missing axiom report for {name}")
    axioms = set(filter(None, (x.strip() for x in (match.group(1) or "").split(","))))
    if axioms - allowed:
        raise SystemExit(f"Unapproved axioms for {name}: {sorted(axioms - allowed)}")
if not expected:
    raise SystemExit("The audit contains no declarations")
print(f"Axiom audit passed for {len(expected)} declarations; only standard Lean axioms occur.")

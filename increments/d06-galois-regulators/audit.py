"""Require the standard axiom list, allowing Lean's pretty printer to break lines."""
from pathlib import Path
import re
import sys

def check(log, expected):
    entries = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.MULTILINE)
    for name in expected:
        reports = [body for theorem, body in entries if theorem == name]
        if not reports:
            raise SystemExit(f"Missing audit for {name}")
        for body in reports:
            if sorted(s.strip() for s in body.split(",")) != ["Classical.choice", "Quot.sound", "propext"]:
                raise SystemExit(f"Unexpected axiom report for {name}: {body}")
        print(f"Checked {name}")

if __name__ == "__main__":
    if len(sys.argv) < 3:
        raise SystemExit("Specify an audit log and the expected declarations")
    check(Path(sys.argv[1]).read_text(encoding="utf-8"), sys.argv[2:])

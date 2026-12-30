"""Check published OpenAI source, MIT comparison inputs and multi-line axiom reports.
Read-only, no upstream compilation and no execution of downloaded code.
"""
import hashlib
import json
import re
import sys
from pathlib import Path
from urllib.request import urlopen

REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
BASE = "https://raw.githubusercontent.com/openai/math/" + REV + "/lean/"
MIT = "https://math.mit.edu/~drew/"
NS = "OAI.NumberTheory.Transcendence."
TASKS = [
    ("schanuel", "Schanuel", "Schanuel", ["schanuel"]),
    ("schanuel", "FourExponentials", "Exponential.FourExponentials",
        ["Exponential.four_exponentials_conjecture"]),
    ("leopoldt", "CurvePeriodApproximation", "CurvePeriods.ApproximationAndSubspace",
        ["CurvePeriods.irrationality_exponent"]),
    ("leopoldt", "ZagierMZV", "MixedTate.ZagierMZV", ["MixedTate.ZagierMZV.zagier_conjecture"]),
    ("leopoldt", "RiemannZetaValues", "MixedTate.RiemannZetaValues",
        ["MixedTate.RiemannZetaValues." + t for t in
         ("irrational_seven", "irrational_nine", "irrational_eleven", "irrational_odd", "transcendental_three")]),
]
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
def audit(text, names):
    pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    for name in names:
        hits = [ax for n,ax in pairs if n == name]
        if len(hits) != 1 or {x.strip() for x in hits[0].split(",")} != EXPECTED:
            raise ValueError((name,hits))

def main():
    hashes, pages = {}, {}
    def read(url):
        if url not in pages:
            with urlopen(url, timeout=40) as response:
                b = response.read()
            hashes[url] = hashlib.sha256(b).hexdigest()
            pages[url] = b.decode("utf-8")
        return pages[url]
    for group, challenge, module, names in TASKS:
        logs = MIT + group + "/logs/"
        challenge_text = read(BASE + "ComparatorChallenges/" + challenge + ".lean")
        saved = read(logs + challenge + ".lean")
        if saved.strip() != challenge_text.strip():
            raise ValueError("MIT input differs for " + challenge)
        proof = read(BASE + (NS + module).replace(".", "/") + ".lean")
        if re.search(r"(?m)^\s*(axiom|sorry|admit)\b", proof):
            raise ValueError("Unexpected placeholder in " + module)
        for n in names:
            if "theorem " + n.split(".")[-1] + " " not in proof:
                raise ValueError("Missing declaration " + n)
        audit(read(logs + "axioms.log"), [NS+n for n in names])
        compare = read(logs + challenge + ".con-leche-compare.log")
        if "(--verified)" not in compare or "exit=0" not in compare:
            raise ValueError("Missing success for " + challenge)
        for n in names:
            if "theorem " + NS + n + " justified by the solution" not in compare:
                raise ValueError("Not justified " + n)
        print(challenge, "same challenge, published axiom checks:", len(names), file=sys.stderr)
    print(json.dumps(hashes, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()

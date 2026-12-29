"""Run inside a Lean 4.33.1 mathlib environment. Argument: pinned Git checkout of open-math-agents."""
import hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
src = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
files = {
    'reductions/oeis-a286297.R1.H2.R1.H1.R1.lean':'983d40df6a7d68091f09938c92098f36a04c164bd3322dd12aa187198c437875',
    'statements/oeis-a286297.lean':'52138ba3c6acf7d0fee37b9c3d575a7d5436d44ed8746866d8f29750d1371c07',
    'reductions/oeis-a286297.R1.lean':'cc0c95d012ecf7af929a77f8e9a647add4e15350de9111b0387d02aa0db719d4',
    'reductions/oeis-a286297.R1.H2.R1.lean':'f245547c4de777f60b51ce503ee65fd7d34ef8c03f2c0e88c593b9bc31c1ce54',
}
for f,d in files.items():
    if hashlib.sha256((repo/f).read_bytes()).hexdigest()!=d: raise SystemExit('Different source: '+f)
P = Path
def prepare():
    s=(repo/'statements/oeis-a286297.lean').read_text()
    s=s.replace('theorem main :','def main : Prop :=').replace(' := by\n  sorry','')
    P('OMAStatements/S_oeis_a286297.lean').write_text(s)
    q=(repo/'reductions/oeis-a286297.R1.lean').read_text()
    P('OMAReductions/R_oeis_a286297_R1.lean').write_text(q.replace('type_of% @OMA.S_oeis_a286297.main','OMA.S_oeis_a286297.main'))
    imports='''import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases'''
    P('OMAStatements/S_oeis_a286297.lean').write_text(s.replace('import Mathlib',imports))
    shutil.copyfile(repo/'reductions/oeis-a286297.R1.H2.R1.lean','OMAReductions/R_oeis_a286297_R1_H2_R1.lean')
    parent = (repo/'reductions/oeis-a286297.R1.H2.R1.H1.R1.lean').read_text()
    P('OMAReductions/R_oeis_a286297_R1_H2_R1_H1_R1.lean').write_text(parent.replace(
        'import OMAReductions.R_oeis_a286297_R1_H2_R1\n',
        'import OMAReductions.R_oeis_a286297_R1_H2_R1\nimport Mathlib.Algebra.BigOperators.Field\n'))
mods = 'OMAStatements/S_oeis_a286297 OMAReductions/R_oeis_a286297_R1 OMAReductions/R_oeis_a286297_R1_H2_R1 Flux Cut Bridge LocalInjection Assembly Bootstrap Tangent Single Search Trace Window Two Rigidity Limits One OMAReductions/R_oeis_a286297_R1_H2_R1_H1_R1 RankWindows Tail Order LateOnes Harmonic Wide Parity LeftCounts ShiftRank Drift RankAll SortCost Price Short FinitePrice Frontier Average Gate Delay Prefix Recovery MeanInput SquareCost MeanCover Packed PackedSound Thirty OneChoice Pairing PairTail Remaining BothWays FourGaps Offset Streams IntegerSlope SlopeTest PeriodMean ResidueCost FiveGaps UniformReturn Transport Exchange GapControl Sharp ParityBias BiasLimits ParityPeriod SixGaps SparseRight AdvanceWindow AdvanceZero Audit'.split()
lean_path = os.pathsep.join(str(Path(d).resolve()) for d in os.environ.get('LEAN_PATH','').split(os.pathsep) if d)
with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    os.environ['LEAN_PATH']=tmp+os.pathsep+lean_path
    for d in ('OMAStatements','OMAReductions'): Path(d).mkdir()
    prepare()
    for mod in mods:
        f=mod+'.lean'
        if '/' not in mod: shutil.copyfile(src/f,f)
        if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b',Path(f).read_text()):
            raise SystemExit('Unexpected placeholder in '+f)
        print(hashlib.sha256(Path(f).read_bytes()).hexdigest()+'  '+f,flush=True)
        command=['lean','-j1','-M6144','-R',tmp,'-o',mod+'.olean',f]
        if mod != 'Audit':
            subprocess.run(command,check=True)
            continue
        report=subprocess.run(command,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(report.stdout,flush=True)
        report.check_returncode()
        names=[s.split()[2] for s in Path(f).read_text().splitlines() if s.startswith('#print axioms ')]
        for name in names:
            if f"'{name}' does not depend on any axioms" in report.stdout: continue
            match=re.search("'"+re.escape(name)+"' depends on axioms: "+r"\[([^\]]+)\]",report.stdout)
            if not match or not set(match.group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unverified dependencies for '+name)
        print('Axiom checks passed for',len(names),'declarations.')

from pathlib import Path
import sys,json
root=Path(__file__).parent
script=(root/'tri_emit.py').read_text().split('for n in map(int,sys.argv[1:])')[0]
script=script.replace('def emit(n):', 'def emit(n, label):').replace("f'cluster{n}.json'", "f'{label}.json'")
script=script.replace('p-W[i]*w for w,p in zip(R,z)','p-W[i]*w+(1000000 if j in a["forbid"].get(str(i),[]) else 0) for j,(w,p) in enumerate(zip(R,z))')
script=script.replace('import Ledger','import PerBoard').replace('Joint{n}', '{label}')
script=script.replace('private def ok (i : Label {n}) (s : Orbit) := decide (', '''private def allowed (i : Label {n}) (s : Orbit) : Bool :=
  decide (i.val ≠ {item-1} ∨ s.val < {low})
private def ok (i : Label {n}) (s : Orbit) := decide (allowed i s = true →''')
script=script.replace('∀ (i : Label {n}) (s : Orbit),','∀ (i : Label {n}) (s : Orbit), allowed i s = true →')
script=script.replace(' text=f"""',' item=int(next(iter(a["forbid"])))\n low=min(a["forbid"][str(item)])\n assert a["forbid"][str(item)]==list(range(low,M))\n threshold=R[low]\n text=f"""')
script=script.replace('theorem cap : OMA.S_oeis_a261177.a {n} ≤ {a[\'cap\']} := by\n  apply local_to_global {a[\'cap\']} P L tag reps (fun i => wt[i.val]!) row price cost menu', '''theorem cap (q : Label {n} ≃ Cell {n}) (condition : radius {n} (q {item-1}) < {threshold}) :
    siteScore q ≤ {a['cap']} := by
  have okc : ∀ c : Cell {n}, radius {n} c < {threshold} → (tag c).val < {low} := by decide +kernel
  have admissible (i : Label {n}) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = {item-1}
    · have e : i = {item-1} := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q {a['cap']} allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu''')
exec(script)
for label in sys.argv[1:]:emit(json.load(open(root/(label+'.json')))['n'],label)

import json,sys
from pathlib import Path
folder=Path(__file__).parent
def fmt(xs):
 def val(x):return str(x) if int(x)>=0 else '('+str(x)+')'
 return '#[\n  '+',\n  '.join(', '.join(val(x) for x in xs[i:i+14]) for i in range(0,len(xs),14)) + ']'
def module(n):
 a=json.load(open(folder/f'pair{n}.json'))
 assert a['scale']==1 and a['n']==n
 sites=list(map(tuple,a['sites'])); R=a['rs']; z=[p-a['z'][0] for p in a['z']]; W=a['w'][1:]
 N=n*n
 fee=[max(w*r-p for r,p in zip(R,z)) for w in W]
 dist=[sum((p-q)**2 for p,q in zip(s,t)) for s in sites for t in sites]
 shell=[sites.index(tuple(sorted((abs(2*i+1-n),abs(2*j+1-n))))) for i in range(n) for j in range(n)]
 ds=list(range(N//3+1,N//2+1))
 extra=[]
 for d in ds:
    def bill(i,s):return fee[i-1]+z[s]-W[i-1]*R[s]
    extra.append(min(bill(d,s)+bill(d*2,t)+a['phi'][d]*dist[len(sites)*s+t] for s in range(len(sites)) for t in range(len(sites))))
 assert sum(fee)+sum(z[s] for s in shell)-sum(extra)-a['base']==a['num']
 print(n,'price total',sum(fee)+sum(z[s] for s in shell),'parity',a['base'],'pair deduction',sum(extra),'cap',a['cap'])
 text=f"""import Orbit

/- A checked orbit table. Equal radii may occur in distinct dihedral orbits.
   Prices were found by a relaxation and are used only through integer inequalities. -/
namespace DelacorteRadialBound.Pair{n}
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
private abbrev J := Fin {len(ds)}
private abbrev Orbit := Fin {len(sites)}
private def divs : J ↪ ℕ := ⟨fun j => j.val+{ds[0]},by
  intro i j h; apply Fin.ext; change i.val+{ds[0]} = j.val+{ds[0]} at h; omega⟩
private def l : J ↪ Label {n} := ⟨fun j => ⟨j.val+{ds[0]-1},by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change i.val+{ds[0]-1} = j.val+{ds[0]-1} at u; omega⟩
private def r : J ↪ Label {n} := ⟨fun j => ⟨2*j.val+{2*ds[0]-1},by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change 2*i.val+{2*ds[0]-1} = 2*j.val+{2*ds[0]-1} at u; omega⟩
private def coeff : Array ℕ := {fmt([0]+[a["phi"][d]*(N//d) for d in range(1,N//2+1)])}
private def lo : Array ℤ := {fmt([v[0] for v in sites])}
private def hi : Array ℤ := {fmt([v[1] for v in sites])}
private def wt : Array ℤ := {fmt(W)}
private def rows : Array ℤ := {fmt(fee)}
private def level : Array ℤ := {fmt(R)}
private def cols : Array ℤ := {fmt(z)}
private def groupFees : Array ℤ := {fmt(extra)}
private def tags : Array Orbit := {fmt(shell)}
private def metric : Array ℤ := {fmt(dist)}
private def which (c : Cell {n}) := tags[{n}*c.1.val+c.2.val]!
private def row (i : Label {n}) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def rad (s : Orbit) := level[s.val]!
private def col (c : Cell {n}) := price (which c)
private def charge (j : J) := groupFees[j.val]!
private def minSum (s t : Orbit) := metric[{len(sites)}*s.val+t.val]!
private theorem table : ∀ d : Fin ({n}*{n}+1), mass {n} d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label {n}, (partialWeight coeff (i.val+1) {N+1} : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label {n}) : weight {n} i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)
private theorem rcheck : ∀ a : Cell {n}, radius {n} a = rad (which a) := by decide +kernel
private theorem prices : ∀ i : Label {n}, ∀ s : Orbit, wt[i.val]! * rad s ≤ row i + price s := by
  decide +kernel
private theorem tag_check : ∀ a : Cell {n},
    lo[(which a).val]! = min |coord {n} a.1| |coord {n} a.2| ∧
    hi[(which a).val]! = max |coord {n} a.1| |coord {n} a.2| := by decide +kernel
private theorem table_check : ∀ i j : Orbit,
    minSum i j = (lo[i.val]! - lo[j.val]!)^2 + (hi[i.val]! - hi[j.val]!)^2 := by decide +kernel
private theorem geometry (a b : Cell {n}) : minSum (which a) (which b) ≤
    (coord {n} a.1 + coord {n} b.1)^2 + (coord {n} a.2 + coord {n} b.2)^2 := by
  rw [table_check,(tag_check a).1,(tag_check b).1,(tag_check a).2,(tag_check b).2]
  exact cheapest _ _ _ _
private def ok (j : J) (s t : Orbit) :=
  decide (
    charge j + parityCharge {n} (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t)
private def page (j : J) := (List.finRange {len(sites)}).all fun s => (List.finRange {len(sites)}).all (ok j s)
{chr(10).join(f'private theorem page{j} : page {j} = true := by decide +kernel' for j in range(len(ds)))}
private theorem pages (j : J) : page j = true := by
  fin_cases j
{chr(10).join(f'  · exact page{j}' for j in range(len(ds)))}
private theorem bill (j : J) (s t : Orbit) :
    charge j + parityCharge {n} (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t := by
  have q := List.all_eq_true.mp (pages j) s (List.mem_finRange s)
  exact of_decide_eq_true (List.all_eq_true.mp q t (List.mem_finRange t))

theorem cap : OMA.S_oeis_a261177.a {n} ≤ {a['cap']} := by
  apply paired {n} {a['cap']} row col divs l r charge (fun d _ => group_card _ _)
  · intro i c
    rw [wcheck,rcheck]; exact prices _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j a b
    rw [wcheck,wcheck,rcheck,rcheck]
    exact (bill j (which a) (which b)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (geometry a b) (by positivity)) _)
  · decide +kernel
end DelacorteRadialBound.Pair{n}
#print axioms DelacorteRadialBound.Pair{n}.cap
"""
 (folder/f'Pair{n}.lean').write_text(text)
for n in map(int,sys.argv[1:]):module(n)

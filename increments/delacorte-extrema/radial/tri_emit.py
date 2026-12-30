from pathlib import Path
import sys,json
folder=Path(__file__).parent
def val(x):return str(x) if int(x)>=0 else '('+str(x)+')'
def nums(xs):return '#['+', '.join(val(x) for x in xs)+']'
def array(xs):return '#[\n  '+',\n  '.join(xs)+']'
def emit(n):
 a=json.load(open(folder/f'cluster{n}.json'))
 assert a['scale']==1
 N=n*n
 ph=a['phi'];W=a['w'];M=len(a['sites']);z=[p-a['z'][0] for p in a['z']]
 R=a['rs'];shell=[a["sites"].index(sorted((abs(2*i+1-n),abs(2*j+1-n)))) for i in range(n) for j in range(n)]
 rows=[0]*(N+1);menus=[[] for i in range(N+1)]
 blocks=[];plans=[];surplus=0
 for (d,L),u in zip(a['groups'],a['u']):
    if not d:
        i,=L
        rows[i]=max(w*W[i]-p for w,p in zip(R,z))
        continue
    matrices=[];shift=0
    for i in L:
        v=[p-W[i]*w for w,p in zip(R,z)]
        if str(i) in a['extra']:
            ex=a['extra'][str(i)]
            if len(L)==2:v=[b+c for b,c in zip(v,ex)]
            else:v=[-c for c in ex]
        if str(i) not in a['extra'] or len(L)==2:shift+=a['z'][0]
        row=-min(v);rows[i]+=row
        matrices.append([r+row for r in v]);menus[i].append(len(blocks))
    u+=shift
    due=-u
    for i in L:
        v=[p-W[i]*w for w,p in zip(R,z)]
        if str(i) in a['extra']:
            ex=a['extra'][str(i)]
            v=[b+c for b,c in zip(v,ex)] if len(L)==2 else [-c for c in ex]
        due-=min(v)
    parity=2*ph[d] if n%2==0 and len(L)==3 else 0
    due=max(0,due+parity)
    surplus+=due-parity
    if len(L)==2:matrices.append([])
    small=[[i for i,v in enumerate(row) if v<due] for row in matrices]
    block=f"⟨{d}, {L[0]-1}, {L[1]-1}, "+(f'some {L[2]-1}' if len(L)==3 else 'none')+', '+', '.join(map(nums,matrices))+f', {due}, {ph[d]}⟩'
    blocks.append(block);plans.append('⟨'+', '.join(str(s) for s in small)+'⟩')
 gross=sum(rows)+sum(z[s] for s in shell)
 print(n,gross,a['base'],surplus,gross-a['base']-surplus,a['num'],len(blocks))
 assert gross-a['base']-surplus<=a['num']
 K=len(blocks)
 def pages(prop):
    return '\n'.join(f'private theorem local{j} : {prop.replace(" j ",f" {j} ")} := by decide +kernel' for j in range(K))
 text=f"""import Ledger
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Joint{n}
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin {M}
private abbrev J := Fin {K}
private def coeff : Array ℕ := {nums([0]+[ph[d]*(N//d) for d in range(1,N//2+1)])}
private def wt : Array ℤ := {nums(W[1:])}
private def rows : Array ℤ := {nums(rows[1:])}
private def cols : Array ℤ := {nums(z)}
private def rad : Array ℤ := {nums(R)}
private def reps : Array Vec := {array([str(tuple(x)) for x in a['sites']])}
private def tags : Array Orbit := {nums(shell)}
private def data : Array (Block {n}) := {array(blocks)}
private def tests : Array Block.Menu := {array(plans)}
private def allocation : Array (Array J) := {array([nums(v) for v in menus[1:]])}
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell {n}) := tags[{n}*c.1.val+c.2.val]!
private def row (i : Label {n}) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label {n}) := allocation[i.val]!.toList.toFinset

private theorem table : ∀ d : Fin ({n}*{n}+1), mass {n} d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label {n}, (partialWeight coeff (i.val+1) {N+1} : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label {n}) : weight {n} i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos {n} c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius {n} c = cost (tag c) := by decide +kernel
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify {M} reps (P j) (L j)
{pages('test j = true')}
private theorem checked (j : J) : test j = true := by
  fin_cases j
{chr(10).join(f'  · exact local{j}' for j in range(K))}

private def ok (i : Label {n}) (s : Orbit) := decide (
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label {n}) (s : Orbit),
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange {N}).all (fun i => (List.finRange {M}).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap : OMA.S_oeis_a261177.a {n} ≤ {a['cap']} := by
  apply local_to_global {a['cap']} P L tag reps (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Joint{n}
#check DelacorteRadialBound.Joint{n}.cap
#print axioms DelacorteRadialBound.Joint{n}.cap
"""
 (folder/f'Joint{n}.lean').write_text(text)
for n in map(int,sys.argv[1:]):emit(n)

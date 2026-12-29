import Kern
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section

structure Seed where
  u : I3 → J → ℤ
  h : Fin 4 → Line
  z : J → Line
  y : J → Line

def Good (s : Seed) : Prop :=
  (∀ i, PureLine (s.h i)) ∧ ∀ i, MixLine (s.z i)
abbrev BK := J → J → Kern
def pk (A : BK) : BK := fun i j => if i=j then A 0 0 + A 1 1 else 0
def kg (a b c d : Line) := kL a b + kL c d
def ggK (h : Fin 4 → Line) : BK := fun i j =>
  if i=0 then
    if j=0 then kg (h 0) (h 0) (h 1) (h 1) + kg (h 1) (h 1) (h 2) (h 2)
    else kg (h 0) (h 1) (h 1) (h 2) + kg (h 1) (h 2) (h 2) (h 3)
  else if j=0 then kg (h 1) (h 0) (h 2) (h 1) + kg (h 2) (h 1) (h 3) (h 2)
    else kg (h 1) (h 1) (h 2) (h 2) + kg (h 2) (h 2) (h 3) (h 3)
def kv (a b : Line) (Z : J → Line) := kL a (Z 0) + kL b (Z 1)
def hhK (h : Fin 4 → Line) (Z : J → Line) : BK := fun i j =>
  if i=0 then
    if j=0 then kv (h 1) (h 2) Z else -kv (h 0) (h 1) Z
  else if j=0 then kv (h 2) (h 3) Z else -kv (h 1) (h 2) Z
def fK (A : BK) : BK := fun i j => flipK (A j i)
def bil (f : Line → Line → Kern) (z : J → Line) : BK := fun i j => f (z i) (z j)
def pf (s : Seed) : BK :=
  let L := bil kL s.z
  let R := bil kR s.z
  let N := bil kN s.z
  let G := ggK s.h
  let H := hhK s.h s.z
  (23:ℤ) • L - (13:ℤ) • pk L + (37:ℤ) • R + (10:ℤ) • pk R +
    (36:ℤ) • (pk N - N) - (46:ℤ) • G + (58:ℤ) • pk G -
    (40:ℤ) • (H + fK H) + (3:ℤ) • pk (bil kR s.y)
def assembled (s : Seed) : Table := fun i j =>
  (s.u i 0*s.u j 0) • pf s 0 0 + (s.u i 1*s.u j 0) • pf s 1 0 +
  ((s.u i 0*s.u j 1) • pf s 0 1 + (s.u i 1*s.u j 1) • pf s 1 1)

def blockval (X : Coord) (A : BK) : Bl := fun i j => ev X (A i j)
theorem block_add (X : Coord) (A B : BK) : blockval X (A+B) = blockval X A + blockval X B := by
  funext i j
  simp only [blockval,Pi.add_apply,ev_add]
theorem block_sub (X : Coord) (A B : BK) : blockval X (A-B) = blockval X A - blockval X B := by
  funext i j
  simp only [blockval,Pi.sub_apply,ev_sub]
theorem block_zsmul (X : Coord) (n : ℤ) (A : BK) :
    blockval X (n • A) = (n:ℝ) • blockval X A := by
  funext i j
  simp only [blockval,Pi.smul_apply,ev_smul,Int.cast_smul_eq_zsmul]
theorem block_flip (X : Coord) (A : BK) : blockval X (fK A) = dual (blockval X A) := by
  funext i j
  exact ev_flip _ _
theorem block_hat (X : Coord) (A : BK) : blockval X (pk A) = hat (blockval X A) := by
  funext i j
  by_cases h : i=j <;> simp [blockval,pk,hat,h,ev_add,ev_zero]
theorem blockL (X : Coord) (z : J → Line) :
    blockval X (bil kL z) = leanL (line X ∘ z) := by
  funext i j
  exact ev_l _ _ _
theorem blockR (X : Coord) (z : J → Line) :
    blockval X (bil kR z) = leanR (line X ∘ z) := by
  funext i j
  exact ev_r _ _ _
theorem blockN (X : Coord) (z : J → Line) :
    blockval X (bil kN z) = leanN (line X ∘ z) := by
  funext i j
  exact ev_n _ _ _
theorem blockG {X : Coord} (s : Seed) {g : Four}
    (h : ∀ i, line X (s.h i) = g i • 1) :
    blockval X (ggK s.h) = gg g := by
  funext i j
  simp only [blockval,ggK,gg,kg,gram,apply_ite (ev X),ev_add,ev_l,h,
    conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,mono,mul_comm (star _)]
theorem blockH {X : Coord} (s : Seed) {g : Four}
    (h : ∀ i, line X (s.h i) = g i • 1) :
    blockval X (hhK s.h s.z) = hh g (line X ∘ s.z) := by
  funext i j
  simp only [blockval,hhK,hh,kv,bridge,apply_ite (ev X),ev_add,ev_l,h,ev_neg,
    Matrix.smul_mul,one_mul,Function.comp_apply]
theorem patch_eq {X : Coord} (s : Seed) {g : Four}
    (h : ∀ i, line X (s.h i) = g i • 1) :
    blockval X (pf s) = patch g (line X ∘ s.z) (line X ∘ s.y) := by
  simp only [pf,block_add,block_sub,block_zsmul,block_hat,block_flip,blockL,
    blockR,blockN,blockG s h,blockH s h,patch,core,Int.cast_ofNat]
def axes (s : Seed) : Matrix I3 J ℂ := Matrix.of fun i j => (s.u i j:ℂ)
theorem assembled_action (X : Coord) (s : Seed) :
    make X (assembled s) = rowMap (axes s) (packB (blockval X (pf s))) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [rowMap_entry]
  simp only [make,assembled,of_apply,ev_add,ev_smul,Matrix.add_apply,Matrix.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_mul,Fin.sum_univ_two,axes,packB,blockval,of_apply,star_intCast]
  ring

theorem sep_seed {X : Coord} (hx : ValidX X) {s : Seed} (hs : Good s) :
    Sep (make X (assembled s)) := by
  obtain ⟨g,hg⟩ := pure_scalars hx
  have e : ∀ i, line X (s.h i) = ((scalar g ∘ s.h) i) • (1:Mat) :=
    fun i => hg _ (hs.1 i)
  rw [assembled_action,patch_eq s e]
  exact sep_map _ (sep_patch _ _ _ fun i => zero_trace hx (hs.2 i))

theorem sep_sum {α : Type} (s : Finset α) (A : α → Op) (h : ∀ i ∈ s, Sep (A i)) :
    Sep (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using Sep.scale (show (0:ℝ) ≤ 0 by simp) (sep_one (κ:=I3) (ι:=I3))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Sep.add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem inverse_scale {A : Op} {r : ℝ} (hr : 0 < r) (h : Sep (r • A)) : Sep A := by
  have he := Sep.scale (inv_nonneg.mpr hr.le) h
  rwa [inv_smul_smul₀ hr.ne'] at he

theorem sep_design {X : Coord} (hx : ValidX X) {α : Type} [Fintype α]
    (s : α → Seed) (w : α → ℤ) (hs : ∀ t, Good (s t)) (hw : ∀ t, 0 ≤ w t) :
    Sep (make X (∑ t, w t • assembled (s t))) := by
  rw [make_sum]
  apply sep_sum
  intro i _
  rw [make_smul]
  exact Sep.scale (by exact_mod_cast hw i) (sep_seed hx (hs i))
end
end Wave.Cube
#print axioms Wave.Cube.sep_design

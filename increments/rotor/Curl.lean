import Dual

/-!
Actual edge conventions, rotor telescoping and the three zero sides.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {u : Pt → ℕ} {ψ : Pt → ℤ}

def Supported (R : ℤ) (u : Pt → ℕ) := ∀ v, v ∉ verts R → u v = 0
def Vanish (R : ℤ) (ψ : Pt → ℤ) :=
  ∀ f ∈ faces R, f.1 = -R ∨ f.1 = R ∨ f.2 = R → ψ f = 0

def along : Compass → Bool
  | south | north => true
  | east | west => false

def org (e : Edge) : Compass → Pt
  | south => (e.2.1+1,e.2.2+1)
  | east => (e.2.1,e.2.2+1)
  | north => (e.2.1+1,e.2.2)
  | west => (e.2.1+1,e.2.2+1)

def paid (t : ℕ) : Compass → ℤ
  | south => ((t:ℤ)+3)/4
  | east => ((t:ℤ)+2)/4
  | north => ((t:ℤ)+1)/4
  | west => (t:ℤ)/4

def stake (u : Pt → ℕ) (d : Compass) (e : Edge) :=
  if e.1 = along d then paid (u (org e d)) d else 0

/-- The oriented edge current. A horizontal dual edge represents a south
step and a vertical dual edge an east step. -/
def J (u : Pt → ℕ) (e : Edge) :=
  stake u south e + stake u east e - stake u north e - stake u west e

theorem southJ (u : Pt → ℕ) (x y : ℤ) :
    J u (true,x,y) = ((u (x+1,y+1):ℤ)+3)/4 - ((u (x+1,y):ℤ)+1)/4 := by
  simp [J,stake,along,org,paid]

theorem eastJ (u : Pt → ℕ) (x y : ℤ) :
    J u (false,x,y) = ((u (x,y+1):ℤ)+2)/4 - (u (x+1,y+1):ℤ)/4 := by
  simp [J,stake,along,org,paid]

def diff (ψ : Pt → ℤ) (e : Edge) := ψ (edgeTip e) - ψ e.2

private theorem back (v : Pt) (d : Compass) :
    org (incident v d) d = v ∧ (incident v d).1 = along d := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [incident,along,org,sw,se,nw]

theorem reindex (R : ℤ) (d : Compass) (f : Edge → ℤ)
    (mode : ∀ e ∈ edges R, e.1 ≠ along d → f e = 0)
    (off : ∀ e ∈ edges R, e.1 = along d → org e d ∉ verts R → f e = 0) :
    ∑ e ∈ edges R, f e = ∑ v ∈ verts R, f (incident v d) := by
  let i (v : Pt) := incident v d
  have inj : Set.InjOn i (verts R : Set Pt) := by
    intro p _ q _ h
    have k := congrArg (fun e => org e d) h
    simpa only [i,(back _ d).1] using k
  have sub : (verts R).image i ⊆ edges R := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact incident_mem hv d
  have eq : ∑ e ∈ (verts R).image i, f e = ∑ e ∈ edges R, f e := by
    apply sum_subset sub
    intro e he hn
    by_cases h : e.1 = along d
    · apply off e he h
      intro inside
      apply hn
      refine mem_image.mpr ⟨org e d,inside,?_⟩
      rcases e with ⟨b,x,y⟩
      cases d <;> simp [i,along,incident,org,sw,se,nw] at h ⊢ <;> simp [h]
    · exact mode e he h
  rw [← eq,sum_image inj]

private theorem directional (hu : Supported R u) (ψ : Pt → ℤ) (d : Compass) :
    ∑ e ∈ edges R, stake u d e * diff ψ e =
      ∑ v ∈ verts R, paid (u v) d * diff ψ (incident v d) := by
  rw [reindex R d]
  · apply sum_congr rfl
    intro v _
    rw [stake,if_pos (back v d).2,(back v d).1]
  · intro e _ ne; simp [stake,ne]
  · intro e _ h ho
    rw [stake,if_pos h,hu _ ho]
    cases d <;> norm_num [paid]

private theorem rotation (ψ : Pt → ℤ) (v : Pt) (t : ℕ) :
    paid t south * diff ψ (incident v south) + paid t east * diff ψ (incident v east)
    - paid t north * diff ψ (incident v north) - paid t west * diff ψ (incident v west) =
    ψ (faceMark true t v) - ψ (sw v) := by
  rcases v with ⟨x,y⟩
  have h := Nat.mod_lt t (by decide : 0 < 4)
  interval_cases z : t%4 <;>
    simp [faceMark,z,diff,incident,sw,se,nw,ne,edgeTip,paid] <;>
    rw [show ((t:ℤ)+3)/4 = (t:ℤ)/4 + (if t%4 = 0 then 0 else 1) by omega,
        show ((t:ℤ)+2)/4 = (t:ℤ)/4 + (if 2 ≤ t%4 then 1 else 0) by omega,
        show ((t:ℤ)+1)/4 = (t:ℤ)/4 + (if t%4 = 3 then 1 else 0) by omega] <;>
    norm_num [z] <;> ring

theorem curl (hu : Supported R u) (ψ : Pt → ℤ) :
    ∑ e ∈ edges R, J u e * diff ψ e =
    ∑ v ∈ verts R, (ψ (faceMark true (u v) v) - ψ (sw v)) := by
  simp only [J,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,directional hu]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun v _ => rotation ψ v (u v))

end RotorDual
#print axioms RotorDual.curl

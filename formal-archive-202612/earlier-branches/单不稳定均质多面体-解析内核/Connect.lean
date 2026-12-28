import Profiles
namespace Lens
open Mesh Shadow

/-- The seven plans of the original 13-step certificate, with N/2 in
the first column. -/
def plan : ℕ → Plan
  | 0 => ⟨36,32,-1250,900,1600,2650⟩
  | 1 => ⟨36,32,-990,780,1650,2650⟩
  | 2 => ⟨46,32,-750,690,1700,2750⟩
  | 3 => ⟨46,32,-590,630,1700,2800⟩
  | 4 => ⟨54,40,-425,580,1600,2800⟩
  | 5 => ⟨50,40,-250,540,1600,2800⟩
  | _ => ⟨46,32,-80,520,1600,2800⟩

theorem planPos (k : ℕ) : 0 < (plan k).half ∧ 0 < (plan k).R := by
  unfold plan
  split <;> decide +kernel

def test (V : Potentials) := full 13 plan (bank 13 plan V)
noncomputable section

variable {m k n : ℕ} {g : ℕ → Plan} {V : Potentials} {X q : ℝ}
def scaled (d : Fin n → ℝ) := fun i => (Q:ℝ)*d i

theorem sumScaled (d : Fin n → ℝ) : (∑ i, scaled d i) = (Q:ℝ)*(∑ i, d i) :=
  (Finset.mul_sum _ _ _).symm

theorem sumMoment (d r : Fin n → ℝ) :
    (∑ i, scaled d i*r i) = (Q:ℝ)*(∑ i, d i*r i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

theorem rescale (d x y : Fin n → ℝ)
    (eq : 3*(∑ i, d i)*q=∑ i, d i*(X+(X-x i)+(X-y i))) :
    3*(∑ i, scaled d i)*q=∑ i, scaled d i*(X+(X-x i)+(X-y i)) := by
  rw [sumScaled,sumMoment d (fun i => X+(X-x i)+(X-y i))]
  linarith only [congrArg (fun t => (Q:ℝ)*t) eq]

theorem fanProfiles (ph : 0 < (g k).half) (pr : 0 < (g k).R)
    (V : Potentials) (d x y : Fin n → ℝ)
    (w : Pair k (m-k) (g k).slope X (∑ i, d i) (∑ i, d i*(x i+y i))) :
    Nonempty (Profiles m g (bank m g V) k X (∑ i, scaled d i)
      (∑ i, scaled d i*(x i+y i))) := by
  rw [sumScaled,sumMoment d (fun i => x i+y i)]
  exact profiles V ph pr w

/-- Only physical edge data and a finite test. No profile, trigonometric
enclosure, angular-range proof or derivative witness is an input. -/
theorem fromFan (pass : full m g (bank m g V) = true)
    (hk : 2*k ≤ m) (ph : 0 < (g k).half) (pr : 0 < (g k).R)
    (f : Fan) (u : Form) (q : ℝ) (cut : Footprint (u.eval f.tip.p) (u.eval f.base) q)
    (d x y : Fin n → ℝ) (hT : 0 < ∑ i, d i)
    (center : u.eval f.centroid.p=X)
    (mom : 3*(∑ i, d i)*q=∑ i, d i*(X+(X-x i)+(X-y i))) (hx : 1/3 ≤ X)
    (w : Pair k (m-k) (g k).slope X (∑ i, d i) (∑ i, d i*(x i+y i))) : False := by
  obtain ⟨prf⟩ := fanProfiles ph pr V d x y w
  exact Mesh.fromFan pass hk f u q cut (scaled d) x y (by rw [sumScaled]; exact mul_pos qp hT)
    center (rescale d x y mom) hx prf

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → Shadow.V} {adj : ι → ι → Prop}

def PolarLink (m : ℕ) (g : ℕ → Plan) (r : Rim v κ) (f : Fan) (L : ℕ → Form) (out : P) :=
  Rooted r f.centroid → ∃ i n, 2*i ≤ m ∧
    ∃ d x y : Fin n → ℝ, 0 < (∑ j, d j) ∧
      1/3 ≤ (L i).eval f.centroid.p ∧
      3*(∑ j, d j)*(L i).eval out = ∑ j, d j*
        ((L i).eval f.centroid.p+((L i).eval f.centroid.p-x j)+((L i).eval f.centroid.p-y j)) ∧
      Nonempty (Pair i (m-i) (g i).slope ((L i).eval f.centroid.p)
        (∑ j, d j) (∑ j, d j*(x j+y j)))

theorem fromPyramid (pass : full m g (bank m g V) = true)
    (regular : ∀ i, 0 < (g i).half ∧ 0 < (g i).R)
    (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j)
    (L : ℕ → Form) (out : P)
    (cut : ∀ i, Footprint ((L i).eval f.tip.p) ((L i).eval f.base) ((L i).eval out))
    (link : PolarLink m g r f L out) : False := by
  apply Mesh.fromPyramid pass r f proper levels one L out cut
  intro root
  obtain ⟨i,n,hi,d,x,y,hT,hx,mom,⟨w⟩⟩ := link root
  exact ⟨i,n,hi,scaled d,x,y,by rw [sumScaled];exact mul_pos qp hT,hx,
    rescale d x y mom,fanProfiles (regular i).1 (regular i).2 V d x y w⟩

theorem thirteen (pass : test V = true) (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j)
    (L : ℕ → Form) (out : P)
    (cut : ∀ i, Footprint ((L i).eval f.tip.p) ((L i).eval f.base) ((L i).eval out))
    (link : PolarLink 13 plan r f L out) : False :=
  fromPyramid (m:=13) (g:=plan) (V:=V) pass planPos r f proper levels one L out cut link

end
end Lens

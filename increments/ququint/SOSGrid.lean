import SOSData
import Coarse

/-!
# Relating rectangle blocks to the actual seventeen-site amplitudes
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintCoarse
namespace QuquintSOS

def loc (n : ℕ) : F2 := ![↑(n/5),↑n]
def num (x : F2) := (x 0).val * 5 + (x 1).val
lemma loc_num (x : F2) : loc (num x) = x := by revert x; decide

def addr (a : Atom) := loc a.x
def sites (r : Block) := r.items.map addr
def amps (u w x : F2) : ℤ :=
  values 4 (x+w+u) * values 4 (x+w) * (values 4 (x+u) * values 4 x)

def atomOK (r : Block) (a : Atom) : Prop :=
  let x := addr a
  let u := loc r.u
  let w := loc r.w
  a.a = amps u w x ∧ a.tag = ([num (x+w), num (x+u)], [num (x+w+u), num x])

def rowOK (r : Block) : Prop :=
  (sites r).Nodup ∧ (∀ a ∈ r.items, atomOK r a) ∧
    ∀ x : F2, x ∉ sites r → amps (loc r.u) (loc r.w) x = 0

def signs (u w : F2) : List (F2 × F2) := [(u,w),(-u,w),(u,-w),(-u,-w)]
def orbit (r : Block) :=
  let u := loc r.u
  let w := loc r.w
  if r.u = r.w then signs u w else signs u w ++ signs w u

noncomputable section

def phased (ξ : F2 → ℂ) (x : F2) : ℂ := plus x * ξ x
def factor := star h * h * (h * star h)

lemma corr_atom (ξ : F2 → ℂ) (u w x : F2) :
    star (phased ξ (x+w+u)) * phased ξ (x+w) *
        (phased ξ (x+u) * star (phased ξ x)) =
    factor * ((amps u w x:ℂ) * eval (ξ ∘ loc)
      ([num (x+w),num (x+u)],[num (x+w+u),num x])) := by
  simp only [eval,prod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Function.comp_apply,loc_num,phased,plus,state,amps,factor,star_mul,star_intCast,star_one,
    Int.cast_mul]
  ring

lemma expand (ξ : F2 → ℂ) (r : Block) (hr : rowOK r) :
    G (phased ξ) (loc r.u) (loc r.w) = factor * lin (ξ ∘ loc) r.items Atom.a := by
  let u := loc r.u
  let w := loc r.w
  let F := fun x => (amps u w x:ℂ) * eval (ξ ∘ loc)
    ([num (x+w),num (x+u)],[num (x+w+u),num x])
  have h1 : G (phased ξ) u w = factor * ∑ x, F x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => corr_atom ξ u w x
  rw [h1]
  congr 1
  have h2 : (∑ x, F x) = ∑ x ∈ (sites r).toFinset, F x := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hx' := hr.2.2 x (by simpa using hx)
    simp [F,u,w,hx']
  rw [h2,List.sum_toFinset _ hr.1,sites,List.map_map,lin]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨ha₁,ha₂⟩ := hr.2.1 a ha
  rw [ha₁,ha₂]
  rfl

lemma term_eq (ξ : F2 → ℂ) (r : Block) (hr : rowOK r) :
    collectedPower (ξ ∘ loc) r =
      291^4 * ((multiplicity r:ℝ) * ‖G (phased ξ) (loc r.u) (loc r.w)‖^2) := by
  rw [expand ξ r hr,norm_mul,mul_pow,collectedPower]
  simp only [factor,norm_mul,norm_star,mul_pow,scale]
  ring

def R (ψ : F2 → ℂ) (t : F2 × F2) := ‖G ψ t.1 t.2‖^2
lemma flip (ψ : F2 → ℂ) (u w : F2) : G ψ u (-w) = star (G ψ u w) := by
  have swap (i j) : G ψ i j = G ψ j i := by
    refine sum_congr rfl fun x _ => ?_
    rw [show x+j+i = x+i+j by abel]
    ring
  rw [swap,even_G,swap w u]

lemma signs_val (ψ : F2 → ℂ) (u w : F2) :
    ((signs u w).map (R ψ)).sum = 4 * ‖G ψ u w‖^2 := by
  simp only [signs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,R,
    even_G,flip,norm_star]
  ring

lemma orbit_val (ψ : F2 → ℂ) (r : Block) :
    ((orbit r).map (R ψ)).sum = (multiplicity r:ℝ)* ‖G ψ (loc r.u) (loc r.w)‖^2 := by
  unfold orbit multiplicity
  dsimp only
  split
  next => rw [signs_val]; norm_num
  next =>
    have swap (i j) : G ψ i j = G ψ j i := by
      refine sum_congr rfl fun x _ => ?_
      rw [show x+j+i = x+i+j by abel]
      ring
    rw [List.map_append,List.sum_append,signs_val,signs_val,swap (loc r.w)]
    push_cast
    ring
end
end QuquintSOS

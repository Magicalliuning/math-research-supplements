import Supports
import OMAStatements.S_two_ququint_maximal_stabilizer_entropy

/-!
# The exact minimum for full support and a sparse repair
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset PhaseBudget
namespace QuquintEdges

def det (u v : F2) := u 0 * v 1 - u 1 * v 0
def spans (M : Finset F2) := ∃ u ∈ M, ∃ v ∈ M, det u v ≠ 0

lemma stepAll {m : F2 → ℝ} {M : Finset F2} {f : F2 → Bool} (hm : ∀ x, 0 < m x)
    (hf : Allowed M m f) {u} (hu : u ∈ M) (x : F2) (t : ZMod 5) :
    f (x + t • u) = f x := by
  have step (y : F2) := hf u hu y (hm y).ne' (hm _).ne'
  have h : ∀ v : ZMod 5, v = 0 ∨ v = 1 ∨ v = 1+1 ∨ v = 1+1+1 ∨ v = 1+1+1+1 := by decide
  rcases h t with rfl|rfl|rfl|rfl|rfl <;>
    simp only [add_smul,zero_smul,one_smul,add_zero,← add_assoc,step]

lemma basis {u v : F2} (h : det u v ≠ 0) (x : F2) :
    ∃ a b : ZMod 5, x = a • u + b • v := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨det x v / det u v,det u x / det u v,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold det
  fin_cases i <;> ring!

lemma test_zero (M : Finset F2) {m : F2 → ℝ} (hm : ∀ x, 0 < m x)
    (hd : Determines (univ.erase 0) M m) (l : F2 → ZMod 5)
    (hl : ∀ x y, l (x+y) = l x + l y) (h0 : ∀ x ∈ M, l x = 0) (x) : l x = 0 := by
  let f := fun y => decide (l y = 0)
  have hf : Allowed M m f := by
    intro u hu y _ _
    simp [f,hl,h0 u hu]
  have e := (full_iff M hm).mp hd f hf x
  have hz : l 0 = 0 := by simpa using (hl 0 0).symm
  simpa [f,hz] using e

theorem independent_iff (M : Finset F2) {m : F2 → ℝ} (hm : ∀ x, 0 < m x) :
    Determines (univ.erase 0) M m ↔ spans M := by
  constructor
  · intro hd
    by_contra h
    unfold spans at h
    push Not at h
    have trivial (u : F2) (hu : u ∈ M) : u 0 = 0 := by
      have he := test_zero M hm hd (det u)
        (by intro x y; simp [det]; ring) (h u hu) ![0,1]
      simpa [det] using he
    have he := test_zero M hm hd (fun u => u 0) (fun _ _ => rfl) trivial ![1,0]
    exact (by decide : (1 : ZMod 5) ≠ 0) he
  · rintro ⟨u,hu,v,hv,h⟩
    rw [full_iff M hm]
    intro f hf x
    obtain ⟨a,b,rfl⟩ := basis h x
    rw [stepAll hm hf hv,← zero_add (a • u), stepAll hm hf hu]

def axes := ((univ : Finset F2).erase 0).filter (fun x => x 0 = 0 ∨ x 1 = 0)
def corner (x : F2) := x = 0 ∨ (x 0 ≠ 0 ∧ x 1 ≠ 0)

lemma travel {M : Finset F2} {m : F2 → ℝ} {b : F2 → ℂ} (h : Free M m b)
    (x y : F2) (hx : m x ≠ 0) (hy : m y ≠ 0) (ha : axes ⊆ M)
    (he : y 0 = x 0 ∨ y 1 = x 1) : b y = b x := by
  by_cases k : y=x
  · rw [k]
  have hm : y-x ∈ axes := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mpr k,mem_univ _⟩,?_⟩
    simpa only [Pi.sub_apply,sub_eq_zero] using he
  have e := h _ (ha hm) x hx (by rwa [add_sub_cancel])
  rwa [add_sub_cancel] at e

theorem oneMore {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x) (hs : ∀ x, m x ≠ 0 ↔ corner x)
    (v : F2) (hv : v 0 ≠ 0) (hw : v 1 ≠ 0) :
    Determines (univ.erase 0) (insert v axes) m := by
  apply byConnectivity _ _ hm
  intro b _ hb
  refine ⟨b 0,?_⟩
  intro x hx
  have h0 := (hs 0).mpr (Or.inl rfl)
  have hn := (hs v).mpr (Or.inr ⟨hv,hw⟩)
  have link := hb v (mem_insert_self _ _) 0 h0 (by rwa [zero_add])
  rw [zero_add] at link
  rcases (hs x).mp hx with rfl|⟨hx0,hx1⟩
  · rfl
  let t : F2 := ![x 0,v 1]
  have ht : m t ≠ 0 := (hs t).mpr (Or.inr ⟨hx0,hw⟩)
  have sub : axes ⊆ insert v axes := subset_insert _ _
  exact (travel hb t x ht hx sub (Or.inl rfl)).trans
    ((travel hb v t hn ht sub (Or.inr rfl)).trans link)

theorem missing {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x) (hs : ∀ x, m x ≠ 0 ↔ corner x) :
    ¬ Determines (univ.erase 0) axes m := by
  intro h
  let f : F2 → Bool := fun x => decide (x = 0)
  have avoid (u : F2) (hu : u ∈ axes) : ¬corner u ∧ ¬corner (-u) := by
    obtain ⟨hn,ha⟩ := mem_filter.mp hu
    have nz := (mem_erase.mp hn).1
    rcases ha with h|h <;> simp [corner,nz,h]
  have hf : Allowed axes m f := by
    intro u hu x hx hy
    have hx0 : x ≠ 0 := by
      intro e
      rw [e,zero_add] at hy
      exact (avoid u hu).1 ((hs _).mp hy)
    have hy0 : x+u ≠ 0 := by
      intro e
      have k : x = -u := eq_neg_of_add_eq_zero_left e
      rw [k] at hx
      exact (avoid u hu).2 ((hs _).mp hx)
    simp [f,hx0,hy0]
  let v : F2 := ![1,1]
  have hv : v ∈ (univ : Finset F2).erase 0 := by decide
  have he := four _ _ ((finite_iff _ _ hm).mp h) hf 0 v hv
    ((hs _).mpr (by unfold corner; decide)) ((hs _).mpr (by unfold corner; decide))
    ((hs _).mpr (by unfold corner; decide)) ((hs _).mpr (by unfold corner; decide))
  exact (by decide : f 0 ≠ f (0+v)) he

theorem repair_iff {m : F2 → ℝ} (hm : ∀ x, 0 ≤ m x) (hs : ∀ x, m x ≠ 0 ↔ corner x)
    {M : Finset F2} (ha : axes ⊆ M) :
    Determines (univ.erase 0) M m ↔ ∃ v ∈ M, v 0 ≠ 0 ∧ v 1 ≠ 0 := by
  constructor
  · intro hd
    by_contra! nh
    apply missing hm hs
    intro p q hp hq h
    apply hd p q hp hq
    intro u hu x
    by_cases hz : u = 0
    · rw [hz,add_zero,amp,amp,star_mul,star_mul]
      have eq (z : ℂ) (hn : ‖z‖=1) :
          star z * star (m x : ℂ) * ((m x : ℂ) * z) =
          star (m x : ℂ) * (m x : ℂ) := by
        calc
          _ = (z * star z) * (star (m x : ℂ) * (m x : ℂ)) := by ring
          _ = _ := by rw [PhaseBudget.cancel hn,one_mul]
      exact (eq _ (hp _)).trans (eq _ (hq _)).symm
    apply h u
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨hz, mem_univ _⟩,?_⟩
    by_cases h0 : u 0 = 0
    · exact Or.inl h0
    exact Or.inr (nh u hu h0)
  · rintro ⟨v,hv,a,b⟩ p q hp hq h
    apply oneMore hm hs v a b p q hp hq
    intro u hu
    exact h u (insert_subset hv ha hu)
end QuquintEdges

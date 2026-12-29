import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A finite prefix bound for a shift on words of fixed length

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
A word is a number padded on the left to width n in base b.
The reverse de Bruijn transition prepends d, then drops the last digit.
Each word has at most b preimages for a fixed d.
-/

namespace Sum301

/-- A single prescribed prepend transports all but at most B.card words
of the corresponding shorter cylinder. -/
theorem transfer {b n k : ℕ} (hb : 1 < b) (hk : k < n)
    {S B : Finset ℕ}
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    (p d : ℕ) (hd : d < b) :
    (S.filter (fun x => x / b^(n-k) = p)).card ≤ B.card +
      b * (S.filter (fun x => x / b^(n-(k+1)) = p + b^k*d)).card := by
  let C := S.filter (fun x => x / b^(n-(k+1)) = p + b^k*d)
  let T := (Finset.range b ×ˢ C).image (fun z => z.1 + b*z.2 - b^n*d)
  have sub : S.filter (fun x => x / b^(n-k) = p) ⊆ B ∪ T := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    by_cases hex : x ∈ B
    · exact Finset.mem_union_left _ hex
    have hx' : (x + b^n*d)/b ∈ C := by
      refine Finset.mem_filter.mpr ⟨move x hx hex d hd,?_⟩
      have hn : b * b^(n-(k+1)) = b^(n-k) := by
        rw [← pow_succ',show n-(k+1)+1=n-k by omega]
      have he : b^n*d = b^(n-k)*(b^k*d) := by
        rw [← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hk.le]
      rw [Nat.div_div_eq_div_mul,hn,he,Nat.add_mul_div_left _ _ (by positivity),hp]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((x+b^n*d)%b,(x+b^n*d)/b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),hx'⟩,
        (show (x+b^n*d)%b + b*((x+b^n*d)/b) - b^n*d = x by
          rw [Nat.mod_add_div, Nat.add_sub_cancel])⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_range]

/-- Quantitative lower bound for every cylinder, with error measured
only at this same width. No prior closure under shorter prefixes is needed. -/
theorem cylinder_bound {b n : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    {k p : ℕ} (hk : k ≤ n) (hp : p < b^k) :
    (b-1)*S.card + B.card ≤
      b^k * ((b-1)*(S.filter (fun x => x / b^(n-k) = p)).card + B.card) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero] at hp
    have eq : S.filter (fun x => x / b^(n-0) = p) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      rw [Nat.sub_zero, Nat.div_eq_of_lt (width x hx)]
      omega
    rw [eq,pow_zero,one_mul]
  | succ k ih =>
    have d : p / b^k < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_succ'];exact hp)
    have step := transfer hb hk (S:=S) (B:=B) move (p%b^k) _ d
    rw [Nat.mod_add_div] at step
    refine (ih (by omega) (Nat.mod_lt p (by positivity))).trans ?_
    rw [pow_succ,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h : (b-1)*B.card + B.card = b*B.card := by
      rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    have z := Nat.mul_le_mul_left (b-1) step
    rw [Nat.mul_add,Nat.mul_left_comm (b-1) b] at z
    rw [Nat.mul_add b]
    omega

theorem covers {b n k : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    (hk : k ≤ n) (small : b^k*B.card < (b-1)*S.card + B.card)
    {p : ℕ} (hp : p < b^k) : ∃ x ∈ S, x / b^(n-k) = p := by
  have h := cylinder_bound hb S B width move hk hp
  by_contra no
  have he : S.filter (fun x => x / b^(n-k) = p) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hx,hq⟩ => no ⟨x,hx,hq⟩
  rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at h
  exact small.not_ge h

end Sum301

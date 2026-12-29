import Growth

/-!
# A266191. Small consecutive products force many distinct actual odd terms
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The windows come from @MonMothma1ABY's PR #392646. The only analytic
input here is the proved subset-sum bound of PR #344571 via Growth.
-/

namespace Odd266.Count
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

noncomputable def core (n : ℕ) := n.divMaxPow 2

lemma core_odd {n : ℕ} (hn : 0 < n) : Odd (core n) := by
  have h : ¬ 2 ∣ core n := Nat.not_dvd_divMaxPow (by decide) hn.ne'
  exact Nat.odd_iff.mpr (by omega)

lemma core_spec (n : ℕ) : n = 2^(padicValNat 2 n) * core n :=
  (Nat.pow_padicValNat_mul_divMaxPow _ _).symm

lemma core_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    core (x*y) = core x * core y := by
  have h := oddPart_mul hx hy
  conv_lhs at h => arg 1; rw [core_spec (x*y)]
  conv_rhs at h =>
    lhs; arg 1; rw [core_spec x]
  conv_rhs at h =>
    rhs; arg 1; rw [core_spec y]
  simpa only [oddPart_pow_two_mul,oddPart_of_odd (core_odd hx),
    oddPart_of_odd (core_odd hy),oddPart_of_odd (core_odd (Nat.mul_pos hx hy))] using h

lemma class_at {n : ℕ} (hn : 2 ≤ n) :
    core (a n) % 4 = if n%3 = 2 then 1 else 3 := by
  have h := oddPart_a_mod_four hn
  conv_lhs at h => lhs; arg 1; rw [core_spec (a n)]
  rwa [oddPart_pow_two_mul,oddPart_of_odd (core_odd (a_pos (by omega)))] at h

lemma core_mem {n N : ℕ} (hn : 1 ≤ n) (hb : n ≤ N+3) : core (a n) ∈ terms N := by
  have ht : a n ∈ terms N := mem_terms_iff_exists_a.mpr ⟨n,hn,hb,rfl⟩
  exact drop_twos N (core (a n)) (padicValNat 2 (a n)) (core_odd (a_pos hn)).pos
    (by rwa [← core_spec])

def height (d : ℕ) := 4000^7 * (4*d+3)^8

noncomputable def pairs (d : ℕ) : Finset ℕ :=
  (Finset.range (16^d)).filter (fun i => core (a (i+2) * a (i+3)) < 256^d)

noncomputable def odds (d r : ℕ) : Finset ℕ :=
  (terms (16^d+2)).toFinset.filter (fun x => x%4 = r)

/-- Each small product bounds the actual terms in all three following slots. -/
lemma short {d i : ℕ} (hi : i ∈ pairs d) {j : ℕ} (hj : j < 3) :
    a (i+4+j) ≤ 4^height d := by
  obtain ⟨hin,hp⟩ := Finset.mem_filter.mp hi
  have hil := Finset.mem_range.mp hin
  have hx := a_pos (n := i+2) (by omega)
  have hy := a_pos (n := i+3) (by omega)
  rw [core_mul hx hy] at hp
  have hbound : 256^d ≤ 4^(4*d+3) := by
    rw [pow_add,pow_mul]
    exact Nat.le_mul_of_pos_right _ (by decide)
  have hn : i+2+4 ≤ 4^(4*d+3) := by
    have hle : 16^d ≤ 256^d := Nat.pow_le_pow_left (by decide) _
    rw [pow_add,pow_mul]
    change i+2+4 ≤ 256^d * 64
    omega
  have hu := core_odd hx
  have hv := core_odd hy
  have h1 := (Nat.le_mul_of_pos_right _ hv.pos).trans (hp.le.trans hbound)
  have h2 := (Nat.le_mul_of_pos_left _ hu.pos).trans (hp.le.trans hbound)
  exact propagate (n := i+2) (t := 4*d+3) (by omega) (by omega) hn
    ⟨_,hu,⟨_,core_spec _⟩,h1⟩ ⟨_,hv,⟨_,core_spec _⟩,h2⟩ _ (by omega) (by omega)

lemma exponent {d i j : ℕ} (hi : i ∈ pairs d) (hj : j < 3) :
    padicValNat 2 (a (i+4+j)) ≤ 2 * height d := by
  let z := a (i+4+j)
  have h : 2^padicValNat 2 z ≤ z := by
    exact Nat.le_of_dvd (a_pos (by omega)) ⟨core z,core_spec z⟩
  have hle := Nat.log_mono_right (b := 2) (h.trans (short hi hj))
  rwa [show (4:ℕ) = 2^2 by decide,← pow_mul,Nat.log_pow (by decide),
    Nat.log_pow (by decide)] at hle

lemma choose_slot (r : ℕ) (hr : r = 1 ∨ r = 3) (i : ℕ) :
    ∃ j : ℕ, j < 3 ∧ core (a (i+4+j)) % 4 = r := by
  have hall (j : ℕ) := class_at (n := i+4+j) (by omega)
  simp_rw [hall]
  rcases hr with rfl|rfl
  · by_cases h : (i+4)%3 = 2
    · exact ⟨0,by decide,if_pos (by omega)⟩
    by_cases h' : (i+4+1)%3 = 2
    · exact ⟨1,by decide,if_pos h'⟩
    exact ⟨2,by decide,if_pos (by omega)⟩
  · by_cases h : (i+4)%3 = 2
    · exact ⟨1,by decide,if_neg (by omega)⟩
    exact ⟨0,by decide,if_neg (by omega)⟩

/-- Unconditional, with the input residue restriction removed.
The right hand side counts actual odd values in the prefix, not visits. -/
theorem inventory (d r : ℕ) (hr : r = 1 ∨ r = 3) :
    (pairs d).card ≤ 3 * ((2 * height d + 1) * (odds d r).card) := by
  choose slot hs hc using choose_slot r hr
  let n := fun i => i+4+slot i
  let F := fun i => (slot i,padicValNat 2 (a (n i)),core (a (n i)))
  let T := Finset.range 3 ×ˢ (Finset.range (2*height d + 1) ×ˢ odds d r)
  have hb : (pairs d).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro i hi
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hs' := hs i
      change F i ∈ T
      simp only [F,T,odds,Finset.mem_product,Finset.mem_range,Finset.mem_filter,List.mem_toFinset]
      refine ⟨hs',Nat.lt_succ_of_le (exponent hi hs'),?_,hc i⟩
      apply core_mem (n := n i) <;> unfold n <;> omega
    · intro i _ j _ he
      have hj : slot i = slot j := congrArg Prod.fst he
      have hae : a (n i) = a (n j) := by
        exact (core_spec _).trans ((congrArg
          (fun p : ℕ × ℕ × ℕ => 2^p.2.1 * p.2.2) he).trans (core_spec _).symm)
      have hn := injection (n i) (n j) (by unfold n; omega) (by unfold n; omega) hae
      unfold n at hn
      omega
  simpa only [T,Finset.card_product,Finset.card_range] using hb

end Odd266.Count

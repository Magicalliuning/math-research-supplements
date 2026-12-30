import OddSet
import Modulus

/-!
# Counting the sets of eligible odd multipliers in A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Fixed t has a sparse fiber of odd x such that xt is fibbinary.
The lower bound uses the residue suffix from Suffix.lean.
-/

namespace Odd266.Fiber
open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H2_R1
open Classical

noncomputable def words (N : ℕ) := (Finset.range N).filter IsFibbinary
noncomputable def fiber (t N : ℕ) :=
  (Finset.range N).filter (fun x => Odd x ∧ IsFibbinary (x*t))

lemma div_four {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (x / 4) := by
  exact ((Odd266.Reflect.split_at x 1).mp hx).2.1

lemma count_words (d : ℕ) : (words (4^d)).card ≤ 3^d := by
  induction d with
  | zero =>
    have h := Finset.card_le_card (Finset.filter_subset IsFibbinary (Finset.range (4^0)))
    simpa only [words,Finset.card_range,pow_zero] using h
  | succ d ih =>
    have hsub : (words (4^(d+1))).card ≤ (words (4^d) ×ˢ Finset.range 3).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x/4, x%4))
      · intro x hx
        obtain ⟨hh,hf⟩ := Finset.mem_filter.mp hx
        have ht := Finset.mem_range.mp hh
        rw [pow_succ] at ht
        have hl : x/4 < 4^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr ht
        have hr := Odd266.Reflect.no_three hf
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hl,div_four hf⟩,Finset.mem_range.mpr (by dsimp;omega)⟩
      · intro x _ y _ h
        have h1 : x/4=y/4 := congrArg Prod.fst h
        have h2 : x%4=y%4 := congrArg Prod.snd h
        omega
    rw [Finset.card_product,Finset.card_range] at hsub
    rw [pow_succ]
    exact hsub.trans (Nat.mul_le_mul_right _ ih)

lemma fiber_upper {t : ℕ} (ht : 0 < t) (N : ℕ) :
    (fiber t N).card ≤ (words (N*t)).card := by
  apply Finset.card_le_card_of_injOn (fun x => x*t)
  · intro x hx
    obtain ⟨hl,_,hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hl) ht),hf⟩
  · exact fun _ _ _ _ h => Nat.mul_right_cancel ht h

lemma extend {t : ℕ} (ht : Odd t) (N w : ℕ) (hw : w ∈ words N) :
    let H := Reflect.stride t
    ∃ x ∈ fiber t (H*N), x*t/H = w := by
  let H := Reflect.stride t
  obtain ⟨hw,hf⟩ := Finset.mem_filter.mp hw
  have hlt := Finset.mem_range.mp hw
  have hp : 0 < H := by unfold H Reflect.stride;positivity
  obtain ⟨b,hb,ho,hfb,hdiv⟩ := Reflect.suffix t ht (H*w) 0
  have hb' : b < H := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hd : t ∣ b+H*w := Nat.dvd_of_mod_eq_zero (by simpa using hdiv)
  obtain ⟨x,hx⟩ := hd
  have he : x*t = b+H*w := (mul_comm _ _).trans hx.symm
  have hq : x*t < H*N := by
    have hl := Nat.mul_le_mul_left H (show w+1 ≤ N from hlt)
    rw [mul_add,mul_one] at hl
    omega
  have hx' := (Nat.le_mul_of_pos_right x ht.pos).trans_lt hq
  have heven : Even H := by
    unfold H Reflect.stride
    exact even_two.pow_of_ne_zero (by omega)
  have hxo : Odd x := (Nat.odd_mul.mp (show Odd (x*t) by
    rw [he];exact ho.add_even (heven.mul_right w))).1
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx',hxo,?_⟩,?_⟩
  · rw [he]
    exact (Reflect.blocks _ hb').mpr ⟨hfb,hf,.inl hb⟩
  · rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hb',zero_add]

theorem fiber_lower_odd {t : ℕ} (ht : Odd t) (N : ℕ) :
    (words N).card ≤ (fiber t (Reflect.stride t*N)).card := by
  let H := Reflect.stride t
  have hs : words N ⊆ (fiber t (H*N)).image (fun x => x*t/H) := by
    intro w hw
    exact Finset.mem_image.mpr (extend ht N w hw)
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem fiber_lower {t : ℕ} (ht : 0 < t) :
    ∃ H : ℕ, 0 < H ∧ ∀ N : ℕ, (words N).card ≤ (fiber t (H*N)).card := by
  let u := t.divMaxPow 2
  have hu : Odd u := by
    have h : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide) ht.ne'
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨Reflect.stride u,by unfold Reflect.stride; positivity,fun N => ?_⟩
  apply (fiber_lower_odd hu N).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,ho,hf⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hl,ho,?_⟩
  have hh := (fib_scale _ (padicValNat 2 t)).mpr hf
  rw [mul_assoc,mul_comm u,Nat.pow_padicValNat_mul_divMaxPow] at hh
  exact hh

end Odd266.Fiber

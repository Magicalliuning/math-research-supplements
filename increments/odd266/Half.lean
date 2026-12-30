import Match

/-!
# At least half of the unrestricted odd inputs survive reflection

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
This is a counting statement about all odd z in the square range.
The inputs produced by the A266191 orbit form a restricted sample.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191
open Classical

def decode (D : ℕ) (p : ℕ × ℕ) := p.2+2*D*p.1
def encode (D z : ℕ) := (z/(2*D),z%(2*D))

lemma decode_encode (D z : ℕ) : decode D (encode D z) = z :=
  Nat.mod_add_div _ _

lemma encode_decode {D : ℕ} {p : ℕ × ℕ} (hp : p.2 < 2*D) :
    encode D (decode D p) = p := by
  unfold encode decode
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hp,
    Nat.mod_eq_of_lt hp,zero_add]

lemma below_square {D : ℕ} {p : ℕ × ℕ} (h : Eligible D p) :
    decode D p < (2*D)^2 := by
  have hl := Nat.mul_le_mul_left (2*D) (show p.1+1 ≤ 2*D from h.1)
  rw [mul_add,mul_one] at hl
  have := h.2.1
  rw [decode,sq]
  omega

noncomputable def sample (D : ℕ) : Finset ℕ :=
  (Finset.range ((2*D)^2)).filter (fun z => Odd z ∧ IsFibbinary ((2*D+1)*z))

lemma sample_input {D z : ℕ} (h : z ∈ sample D) : Eligible D (encode D z) := by
  obtain ⟨hl,ho,hf⟩ := Finset.mem_filter.mp h
  have hz := Finset.mem_range.mp hl
  have hD : 0 < 2*D := by
    by_contra! hh
    have : 2*D=0 := by omega
    rw [this] at hz
    simp at hz
  unfold Eligible
  change z/(2*D) < 2*D ∧ z%(2*D) < 2*D ∧ Odd (z%(2*D)) ∧
    IsFibbinary ((2*D+1)*decode D (encode D z))
  rw [decode_encode]
  exact ⟨(Nat.div_lt_iff_lt_mul hD).mpr (by rwa [sq] at hz),Nat.mod_lt _ hD,
    Nat.odd_iff.mpr (by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 D)]; exact Nat.odd_iff.mp ho),hf⟩

lemma sample_output {D : ℕ} {p : ℕ × ℕ} (h : Eligible D p) :
    decode D p ∈ sample D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (below_square h),?_,h.2.2.2⟩
  have := Nat.odd_iff.mp h.2.2.1
  rw [decode,mul_assoc]
  exact Nat.odd_iff.mpr (by omega)

def imageWord (D z : ℕ) := decode D (send D (encode D z))

theorem recover_word {D k z : ℕ} (hd : D = 2^(k+2)) (h : z ∈ sample D)
    (hf : ¬ IsFibbinary z) :
    imageWord D z ∈ sample D ∧ IsFibbinary (imageWord D z) ∧
    decode D (recover D (encode D (imageWord D z))) = z := by
  have hf' : Fail D (encode D z) := by
    refine ⟨sample_input h,?_⟩
    change ¬ IsFibbinary (decode D (encode D z))
    rwa [decode_encode]
  obtain ⟨⟨hel,hf''⟩,he⟩ := matching hd _ hf'
  refine ⟨sample_output hel,hf'',?_⟩
  rw [imageWord,encode_decode hel.2.1,he,decode_encode]

/-- Each failure in S contributes once, either through its distinct
passing image in S or through a missing image in the ambient square. -/
theorem defect_bound {D k : ℕ} (hd : D = 2^(k+2)) (S : Finset ℕ)
    (hs : S ⊆ sample D) :
    S.card ≤ 2 * (S.filter IsFibbinary).card +
      (S.filter (fun z => ¬ IsFibbinary z ∧ imageWord D z ∉ S)).card := by
  let A := S.filter (fun z => ¬ IsFibbinary z)
  let I := A.filter (fun z => imageWord D z ∈ S)
  let E := S.filter (fun z => ¬ IsFibbinary z ∧ imageWord D z ∉ S)
  have hsub : A ⊆ I ∪ E := by
    intro z hz
    obtain ⟨hz',hf⟩ := Finset.mem_filter.mp hz
    by_cases h : imageWord D z ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz',hf,h⟩)
  have hback (z : ℕ) (hz : z ∈ I) :
      imageWord D z ∈ S.filter IsFibbinary ∧
      decode D (recover D (encode D (imageWord D z))) = z := by
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz',hf⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hf',he⟩ := recover_word hd (hs hz') hf
    exact ⟨Finset.mem_filter.mpr ⟨hi,hf'⟩,he⟩
  have hcard : I.card ≤ (S.filter IsFibbinary).card := by
    apply Finset.card_le_card_of_injOn (imageWord D)
    · exact fun z hz => (hback z hz).1
    · intro x hx y hy he
      exact (hback x hx).2.symm.trans ((congrArg
        (fun w => decode D (recover D (encode D w))) he).trans (hback y hy).2)
  have hA := (Finset.card_le_card hsub).trans (Finset.card_union_le I E)
  have he : (S.filter IsFibbinary).card + A.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := IsFibbinary)
  change S.card ≤ 2 * (S.filter IsFibbinary).card + E.card
  omega

theorem half (k : ℕ) :
    let B := 2^(k+3)
    let S := (Finset.range (B^2)).filter (fun z => Odd z ∧ IsFibbinary ((B+1)*z))
    S.card ≤ 2 * (S.filter IsFibbinary).card := by
  let D := 2^(k+2)
  have hd : D = 2^(k+2) := rfl
  have h := defect_bound hd (sample D) (Finset.Subset.refl _)
  have hempty : ((sample D).filter
      (fun z => ¬ IsFibbinary z ∧ imageWord D z ∉ sample D)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hf,hm⟩ := Finset.mem_filter.mp hz
    exact hm (recover_word hd hz hf).1
  rw [hempty,Finset.card_empty,add_zero] at h
  dsimp only
  rw [show 2^(k+3) = 2*D by exact pow_succ' 2 (k+2)]
  exact h

end Odd266.Reflect

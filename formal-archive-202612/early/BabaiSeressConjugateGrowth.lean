import BabaiSeressCommutingWords
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# 从任意非平凡词出发扩张共轭元所生成的子群

`layers r` 由原共轭词长不超过 `r` 的共轭像生成。若相邻两层相同，
则这一层被原生成集归一化，故为正规子群。严格增长的一步至少使群阶翻倍。
-/

namespace BabaiSeressConjugateGrowth

open Finset Equiv Equiv.Perm BabaiSeressDiameterTransfer BabaiSeressCommutingWords

variable {G : Type*} [Group G] {S T : Set G}

private theorem short_samples [Finite G] {L : ℕ} (letters : ∀ t ∈ T, Short S L t)
    (r : ℕ) (room : r < Nat.card (Subgroup.closure T)) :
    ∃ A : Finset G, A.card = r+1 ∧ 1 ∈ A ∧
      ∀ a ∈ A, a ∈ Subgroup.closure T ∧ Short S (r*L) a := by
  classical
  induction r with
  | zero =>
    refine ⟨{1}, by simp, by simp, ?_⟩
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact ⟨(Subgroup.closure T).one_mem, fun x => by simp⟩
  | succ r ih =>
    obtain ⟨A, card, one, short⟩ := ih (by omega)
    let step (t : G) := ∀ a ∈ A, t*a ∈ A
    have compose {a b : G} (ha : step a) (hb : step b) : step (a*b) :=
      fun x hx => mul_assoc a b x ▸ ha _ (hb _ hx)
    have escape : ∃ t ∈ T, ¬step t ∨ ¬step t⁻¹ := by
      by_contra! trapped
      have acts (a : G) (ha : a ∈ Subgroup.closure T) : step a ∧ step a⁻¹ := by
        induction ha using Subgroup.closure_induction with
        | mem t ht => exact trapped t ht
        | one => simp [step]
        | mul a b _ _ ha hb => exact ⟨compose ha.1 hb.1, by simpa using compose hb.2 ha.2⟩
        | inv a _ ha => simpa using And.intro ha.2 ha.1
      have inc (a : Subgroup.closure T) : (a:G) ∈ A := by simpa using (acts a a.2).1 _ one
      have lim := Nat.card_le_card_of_injective (fun a : Subgroup.closure T => (⟨a.val, inc a⟩ : A))
        (fun _ _ eq => Subtype.ext (congrArg (fun t : A => (t:G)) eq))
      have lim' : Nat.card (Subgroup.closure T) ≤ A.card := by simpa using lim
      omega
    obtain ⟨t, ht, moves⟩ := escape
    have add {v : G} (mv : ¬step v) (mem : v ∈ Subgroup.closure T) (cost : Short S L v) :
        ∃ A' : Finset G, A'.card = r.succ+1 ∧ 1 ∈ A' ∧
          ∀ a ∈ A', a ∈ Subgroup.closure T ∧ Short S (r.succ*L) a := by
      obtain ⟨a, ha, out⟩ : ∃ a ∈ A, v*a ∉ A := by simpa [step] using mv
      refine ⟨insert (v*a) A, by simp [out, card], mem_insert_of_mem one, ?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact ⟨(Subgroup.closure T).mul_mem mem (short a ha).1,
          by simpa [Nat.succ_mul, Nat.add_comm] using short_mul cost (short a ha).2⟩
      · exact ⟨(short b hb).1, short_mono (by rw [Nat.succ_mul]; omega) (short b hb).2⟩
    exact moves.elim (fun no => add no (Subgroup.subset_closure ht) (letters t ht))
      (fun no => add no ((Subgroup.closure T).inv_mem (Subgroup.subset_closure ht)) (short_inv (letters t ht)))

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped IsMulCommutative in
theorem fixed_points_of_large_commuting_subgroup {S T : Set (alternatingGroup X)} {L : ℕ}
    (hn : 0 < Fintype.card X) (letters : ∀ t ∈ T, Short S L t)
    (comm : ∀ s ∈ T, ∀ t ∈ T, s*t=t*s)
    (large : Fintype.card X < Nat.card (Subgroup.closure T)) :
    ∃ c : alternatingGroup X, c ≠ 1 ∧ Short S (2*Fintype.card X*L) c ∧
      Fintype.card X ≤ (Nat.card {x : X // (c : Perm X) x = x})^2 := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp hn
  obtain ⟨A, hA, _, costs⟩ := short_samples letters (Fintype.card X) large
  have := Subgroup.isMulCommutative_closure comm
  let a (i : A) : Subgroup.closure T := ⟨i.val, (costs _ i.2).1⟩
  obtain ⟨i,j,ne,fix⟩ := commuting_agreement (X := X) a (by simp [hA])
  let c := j.val⁻¹*i.val
  refine ⟨c, ?_, ?_, ?_⟩
  · exact fun eq => ne (Subtype.ext ((inv_mul_eq_one.mp eq).symm))
  · simpa [c, two_mul, Nat.add_mul] using short_mul (short_inv (costs _ j.2).2) (costs _ i.2).2
  · have same : Nat.card {x : X // a i • x = a j • x} =
        Nat.card {x : X // (c : Perm X) x = x} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      change (i.val : Perm X) x = (j.val : Perm X) x ↔
        (j.val : Perm X)⁻¹ ((i.val : Perm X) x) = x
      exact (Equiv.symm_apply_eq _).symm
    rwa [same] at fix

private def conjugates (S : Set G) (p : G) (r : ℕ) : Set G :=
  {a | ∃ h : G, Short S r h ∧ a = h*p*h⁻¹}

private def layers (S : Set G) (p : G) (r : ℕ) := Subgroup.closure (conjugates S p r)

private theorem increasing (p : G) : Monotone (layers S p) := by
  intro i j le
  apply Subgroup.closure_mono
  rintro a ⟨h, hcost, eq⟩
  exact ⟨h, short_mono le hcost, eq⟩

private theorem full_of_stationary [IsSimpleGroup G] (gen : Subgroup.closure S = ⊤)
    {p : G} (ne : p ≠ 1) {r : ℕ} (stop : layers S p (r+1) = layers S p r) :
    layers S p r = ⊤ := by
  let H := layers S p r
  have closed {s : G} (hs : Short S 1 s) (a : G) (ha : a ∈ H) : s*a*s⁻¹ ∈ H := by
    change a ∈ Subgroup.closure _ at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k, ck, rfl⟩ := ha
      rw [← show layers S p r = H from rfl, ← stop]
      apply Subgroup.subset_closure
      exact ⟨s*k, by simpa [Nat.add_comm] using short_mul hs ck, by group⟩
    | one => simp
    | mul a b _ _ ha hb => convert H.mul_mem ha hb using 1; group
    | inv a _ ha => convert H.inv_mem ha using 1; group
  have normal : H.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen, Subgroup.closure_le]
    intro s hs
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    constructor
    · exact closed (short_generator hs) a
    · intro ha
      simpa [mul_assoc] using closed (short_inv (short_generator hs)) _ ha
  apply normal.eq_bot_or_eq_top.resolve_left
  intro bot
  have hp : p ∈ H := Subgroup.subset_closure (show p ∈ conjugates S p r from
    ⟨1, fun x => by simp, by simp⟩)
  exact ne (by simpa [bot] using hp)

private theorem grow_or_full [Finite G] [IsSimpleGroup G] (gen : Subgroup.closure S = ⊤)
    {p : G} (ne : p ≠ 1) (r : ℕ) : 2^r ≤ Nat.card (layers S p r) ∨ layers S p r = ⊤ := by
  induction r with
  | zero => exact Or.inl (Nat.card_pos (α := layers S p 0))
  | succ r ih =>
    have inc := increasing (S := S) p (show r ≤ r+1 by omega)
    rcases ih with big | full
    · by_cases eq : layers S p (r+1) = layers S p r
      · exact Or.inr (eq.trans (full_of_stationary gen ne eq))
      · have lt : layers S p r < layers S p (r+1) := lt_of_le_of_ne inc (Ne.symm eq)
        have strict : Nat.card (layers S p r) < Nat.card (layers S p (r+1)) :=
          Set.ncard_lt_ncard (show (layers S p r : Set G) ⊂ (layers S p (r+1) : Set G) from lt)
        obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le inc
        have two : 2 ≤ d := by
          by_contra! low
          interval_cases d <;> simp_all
        exact Or.inl (by rw [pow_succ, hd]; exact Nat.mul_le_mul big two)
    · exact Or.inr (top_unique (full ▸ inc))

theorem short_conjugates_generate [Finite G] [IsSimpleGroup G] (gen : Subgroup.closure S = ⊤)
    {p : G} (ne : p ≠ 1) (r : ℕ) (depth : Nat.card G < 2^r) :
    Subgroup.closure {a : G | ∃ h : G, Short S r h ∧ a=h*p*h⁻¹} = ⊤ := by
  rcases grow_or_full gen ne r with big | full
  · have le := Nat.card_le_card_of_injective ((layers S p r).subtype) Subtype.val_injective
    exact (depth.not_ge (big.trans le)).elim
  · exact full

theorem many_fixed_or_noncommuting_conjugates {S : Set (alternatingGroup X)} {K r : ℕ}
    (hn : 5 ≤ Fintype.card X) (gen : Subgroup.closure S = ⊤) {p : alternatingGroup X}
    (ne : p ≠ 1) (cost : Short S K p) (depth : Fintype.card X < 2^r) :
    (∃ c : alternatingGroup X, c ≠ 1 ∧ Short S (2*Fintype.card X*(K+2*r)) c ∧
      Fintype.card X ≤ (Nat.card {x : X // (c : Perm X) x = x})^2) ∨
    ∃ h : alternatingGroup X, Short S (2*r) h ∧ ¬Commute p (h*p*h⁻¹) := by
  classical
  have := alternatingGroup.isSimpleGroup (α := X) (by simpa)
  let T := conjugates S p r
  by_cases comm : ∀ a ∈ T, ∀ b ∈ T, a*b = b*a
  · left
    apply fixed_points_of_large_commuting_subgroup (T := T) (by omega) _ comm
    · rcases grow_or_full gen ne r with big | all
      · exact depth.trans_le big
      · change Fintype.card X < Nat.card (layers S p r)
        rw [all, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
        have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        rw [card_alternatingGroup]
        have fac := Nat.factorial_dvd_factorial (show 3 ≤ Fintype.card X - 1 by omega)
        have low := Nat.le_of_dvd (Nat.factorial_pos _) fac
        have fact : (Fintype.card X).factorial = Fintype.card X * (Fintype.card X - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card X by omega)]
          rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
        norm_num at low
        have := Nat.mul_le_mul_left (Fintype.card X) low
        omega
    · rintro a ⟨h, hh, rfl⟩
      exact short_mono (by omega) (short_mul (short_mul hh cost) (short_inv hh))
  · right
    push Not at comm
    obtain ⟨_, ⟨u, cu, rfl⟩, _, ⟨v, cv, rfl⟩, bad⟩ := comm
    refine ⟨u⁻¹*v, short_mono (by omega) (short_mul (short_inv cu) cv), ?_⟩
    intro eq
    apply bad
    calc
      _ = u*(p*((u⁻¹*v)*p*(u⁻¹*v)⁻¹))*u⁻¹ := by group
      _ = u*(((u⁻¹*v)*p*(u⁻¹*v)⁻¹)*p)*u⁻¹ := by rw [eq.eq]
      _ = _ := by group

end BabaiSeressConjugateGrowth

#print axioms BabaiSeressConjugateGrowth.many_fixed_or_noncommuting_conjugates

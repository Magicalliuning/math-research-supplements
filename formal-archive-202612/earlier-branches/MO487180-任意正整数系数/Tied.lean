import Mathlib

/-! Finite tie systems on arbitrary finite probe sets.
These statements do not assume a coefficient cap or a specific floor model. -/

namespace TiedFamilies

variable {R I : Type}
variable (f : I → R → ℤ)

def Strict (S : Finset R) (x : R) : Prop :=
  x ∈ S ∧ ∃ i, ∀ y ∈ S, y ≠ x → f i x < f i y

def Tied (S : Finset R) : Prop :=
  S.Nonempty ∧ ¬ ∃ x, Strict f S x

def Minimal (S : Finset R) : Prop :=
  Tied f S ∧ ∀ T ⊆ S, Tied f T → T = S

inductive Peels [DecidableEq R] : Finset R → Prop
  | empty : Peels ∅
  | step {S : Finset R} {x : R} : Strict f S x → Peels (S.erase x) → Peels S

theorem strict_smaller {S T : Finset R} {x : R} (hx : Strict f S x)
    (h : T ⊆ S) (ht : x ∈ T) : Strict f T x := by
  obtain ⟨_,i,hi⟩ := hx
  exact ⟨ht,i,fun y hy => hi y (h hy)⟩

theorem peels_iff [DecidableEq R] (S : Finset R) :
    Peels f S ↔ ∀ T ⊆ S, ¬ Tied f T := by
  constructor
  · intro hp
    induction hp with
    | empty =>
      intro T h bad
      obtain ⟨x,hx⟩ := bad.1
      exact Finset.notMem_empty x (h hx)
    | @step S x hw _ ih =>
      intro T h bad
      by_cases hx : x ∈ T
      · exact bad.2 ⟨x,strict_smaller f hw h hx⟩
      · apply ih T _ bad
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy),h hy⟩
  · induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro h
      by_cases hs : S.Nonempty
      · have hw : ∃ x, Strict f S x := by
          by_contra hn
          exact h S (Finset.Subset.refl _) ⟨hs,hn⟩
        obtain ⟨x,hx⟩ := hw
        apply Peels.step hx
        refine ih _ (Finset.erase_ssubset hx.1) ?_
        intro T ht
        exact h T (Finset.Subset.trans ht (Finset.erase_subset _ _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact Peels.empty

theorem minimal_iff [DecidableEq R] (S : Finset R) :
    Minimal f S ↔ Tied f S ∧ ∀ x ∈ S, Peels f (S.erase x) := by
  constructor
  · rintro ⟨h,hm⟩
    refine ⟨h,fun x hx => (peels_iff f _).mpr ?_⟩
    intro T ht bad
    have he := hm T (Finset.Subset.trans ht (Finset.erase_subset _ _)) bad
    subst T
    exact Finset.notMem_erase x S (ht hx)
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    intro T ht bad
    apply Finset.Subset.antisymm ht
    intro x hx
    by_contra hn
    apply (peels_iff f _).mp (hp x hx) T _ bad
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hy),ht hy⟩

theorem protect {S : Finset R} (bad : Tied f S) (i : I) :
    ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ f i x = f i y ∧ ∀ z ∈ S, f i x ≤ f i z := by
  obtain ⟨x,hx,h⟩ := Finset.exists_min_image S (f i) bad.1
  have hn : ¬ ∀ z ∈ S, z ≠ x → f i x < f i z :=
    fun g => bad.2 ⟨x,hx,i,g⟩
  push Not at hn
  obtain ⟨y,hy,hne,hv⟩ := hn
  exact ⟨x,hx,y,hy,hne,le_antisymm (h y hy) hv,h⟩

theorem pair_cover [Fintype I] [Nonempty I] (S : Finset R) (hm : Minimal f S) :
    S.card ≤ 2 * Fintype.card I := by
  classical
  choose x hx y hy hne heq hmin using protect f hm.1
  let T := (Finset.univ.image x) ∪ (Finset.univ.image y)
  have ax (i : I) : x i ∈ T :=
    Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have ay (i : I) : y i ∈ T :=
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hsub : T ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      exact hx i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp b
      exact hy i
  have hb : Tied f T := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    refine ⟨⟨_,ax i₀⟩,?_⟩
    rintro ⟨z,hz,i,hi⟩
    by_cases h : x i = z
    · subst z
      exact (ne_of_lt (hi _ (ay i) (hne i))) (heq i)
    · exact (not_lt_of_ge (hmin i z (hsub hz))) (hi _ (ax i) h)
  rw [← hm.2 T hsub hb, two_mul]
  exact le_trans (Finset.card_union_le _ _) (add_le_add
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))

/-- Any two equal values on a given probe must belong to its designated pair.
Every row is designated by some probe. -/
theorem private_pairs (S : Finset R) (bad : Tied f S)
    (p q : I → R) (cover : ∀ z ∈ S, ∃ i, z = p i ∨ z = q i)
    (only : ∀ i, ∀ x ∈ S, ∀ y ∈ S, y ≠ x → f i x = f i y →
      (x = p i ∧ y = q i) ∨ (x = q i ∧ y = p i)) :
    Minimal f S := by
  refine ⟨bad,?_⟩
  intro T sub h
  apply Finset.Subset.antisymm sub
  intro z hz
  obtain ⟨i,hi⟩ := cover z hz
  obtain ⟨x,hx,y,hy,ne,eq,_⟩ := protect f h i
  have hp := only i x (sub hx) y (sub hy) ne eq
  rcases hp with ⟨a,b⟩|⟨a,b⟩ <;> rcases hi with e|e
  · exact (e.trans a.symm).symm ▸ hx
  · exact (e.trans b.symm).symm ▸ hy
  · exact (e.trans b.symm).symm ▸ hy
  · exact (e.trans a.symm).symm ▸ hx

#print axioms peels_iff
#print axioms minimal_iff
#print axioms protect
#print axioms pair_cover
#print axioms private_pairs

end TiedFamilies

namespace TiedFamilies

noncomputable section

def probes (d : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Icc 1 d).biUnion fun b =>
    (Finset.Ico 1 b).image fun (a : ℕ) => (a:ℝ) / (b:ℝ)

theorem probe_pos {d : ℕ} {t : ℝ} (h : t ∈ probes d) : 0 < t := by
  classical
  obtain ⟨b,hb,hb'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb'
  have ha' : 0 < a := (Finset.mem_Ico.mp ha).1
  have hb'' : 0 < b := (Finset.mem_Icc.mp hb).1
  exact div_pos (by exact_mod_cast ha') (by exact_mod_cast hb'')

theorem probe_exists {d : ℕ} (hd : 2 ≤ d) : (probes d).Nonempty := by
  classical
  refine ⟨(1:ℝ)/2,Finset.mem_biUnion.mpr ⟨2,Finset.mem_Icc.mpr ⟨by decide,hd⟩,?_⟩⟩
  exact Finset.mem_image.mpr ⟨1,Finset.mem_Ico.mpr ⟨by decide,by decide⟩,by norm_num⟩

def value (r : List ℕ) (x : ℝ) : ℤ :=
  (r.map fun a => ⌊(a:ℝ)*x⌋).sum

def Bounded (d : ℕ) (r : List ℕ) := ∀ a ∈ r, 0 < a ∧ a ≤ d

theorem round_down (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    ∃ u : ℝ, (u = 0 ∨ u ∈ probes d) ∧
      ∀ r, Bounded d r → value r u = value r t := by
  classical
  let L := (insert 0 (probes d)).filter (· ≤ t)
  have hl : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ht⟩⟩
  let u := L.max' hl
  obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  have single (a : ℕ) (hp : 0 < a) (ha : a ≤ d) :
      ⌊(a:ℝ)*u⌋ = ⌊(a:ℝ)*t⌋ := by
    have hpos : 0 < (a:ℝ) := by exact_mod_cast hp
    apply le_antisymm (Int.floor_mono (mul_le_mul_of_nonneg_left hle hpos.le))
    let z := ⌊(a:ℝ)*t⌋
    have h0 : 0 ≤ z := Int.floor_nonneg.mpr (mul_nonneg hpos.le ht)
    have hz : (z:ℝ) ≤ a*t := Int.floor_le _
    have hlt : (z:ℝ) < a := lt_of_le_of_lt hz (mul_lt_of_lt_one_right hpos hu)
    have hl' : (z:ℝ)/a ∈ L := by
      apply Finset.mem_filter.mpr
      refine ⟨?_,(div_le_iff₀ hpos).mpr (by rwa [mul_comm t])⟩
      by_cases h : z = 0
      · simp [h]
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_Icc.mpr ⟨hp,ha⟩,?_⟩)
      have hza : z < (a:ℤ) := by exact_mod_cast hlt
      exact Finset.mem_image.mpr ⟨z.toNat,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
        by rw [← Int.cast_natCast,Int.toNat_of_nonneg h0]⟩
    have hzu : (z:ℝ)/a ≤ u := Finset.le_max' _ _ hl'
    apply Int.le_floor.mpr
    change (z:ℝ) ≤ (a:ℝ)*u
    rw [mul_comm (a:ℝ)]
    exact (div_le_iff₀ hpos).mp hzu
  refine ⟨u,Finset.mem_insert.mp hmem,?_⟩
  intro r hr
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨hp,ha⟩ := hr a (by simp)
    have h := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    change ⌊(a:ℝ)*u⌋ + value r u = ⌊(a:ℝ)*t⌋ + value r t
    rw [single a hp ha,h]

theorem shift (r : List ℕ) (n : ℤ) (t : ℝ) :
    value r (n+t) = (r.sum:ℤ)*n + value r t := by
  induction r with
  | nil => simp [value]
  | cons a r ih =>
    have h : (a:ℝ)*(n+t) = (↑((a:ℤ)*n):ℝ) + a*t := by push_cast; ring
    change ⌊(a:ℝ)*(n+t)⌋ + value r (n+t) =
      ((a::r).sum:ℤ)*n + (⌊(a:ℝ)*t⌋ + value r t)
    rw [h,Int.floor_intCast_add,ih,List.sum_cons]
    push_cast
    ring

variable {R : Type} {d M : ℕ}

def RealTest (r : R → List ℕ) (x : {t : ℝ // 0 < t}) (p : R) : ℤ := value (r p) x
def FinTest (d : ℕ) (r : R → List ℕ) (x : ↥(probes d)) (p : R) : ℤ := value (r p) x

theorem finite_iff (hd : 2 ≤ d) (r : R → List ℕ) (h : ∀ p, Bounded d (r p))
    (hs : ∀ p, (r p).sum = M) (S : Finset R) (p : R) :
    Strict (RealTest r) S p ↔ Strict (FinTest d r) S p := by
  constructor
  · rintro ⟨hp,⟨x,_⟩,hx⟩
    obtain ⟨u,hu,hv⟩ := round_down d (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x)
    have hw (a : R) : value (r a) x = (M:ℤ)*⌊x⌋ + value (r a) u := by
      have he := shift (r a) ⌊x⌋ (Int.fract x)
      rw [Int.floor_add_fract,hs a,← hv _ (h a)] at he
      exact he
    have hl (q : R) (hq : q ∈ S) (hn : q ≠ p) : value (r p) u < value (r q) u := by
      have hy : value (r p) x < value (r q) x := hx q hq hn
      rw [hw p,hw q] at hy
      exact lt_of_add_lt_add_left hy
    rcases hu with hu|hu
    · obtain ⟨v,hv'⟩ := probe_exists hd
      refine ⟨hp,⟨v,hv'⟩,fun q hq hn => ?_⟩
      have hy := hl q hq hn
      have zero (l : List ℕ) : value l 0 = 0 := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          change ⌊(a:ℝ)*0⌋ + value l 0 = 0
          rw [ih,mul_zero,Int.floor_zero,zero_add]
      rw [hu,zero,zero] at hy
      exact (lt_irrefl _ hy).elim
    · exact ⟨hp,⟨u,hu⟩,hl⟩
  · rintro ⟨hp,⟨x,hx⟩,hw⟩
    exact ⟨hp,⟨x,probe_pos hx⟩,hw⟩

theorem reduction (hd : 2 ≤ d) (r : R → List ℕ) (h : ∀ p, Bounded d (r p))
    (hs : ∀ p, (r p).sum = M) (S : Finset R) :
    Minimal (RealTest r) S ↔ Minimal (FinTest d r) S := by
  simp only [Minimal,Tied,finite_iff hd r h hs]

theorem sharp_upper (hd : 2 ≤ d) (r : R → List ℕ) (h : ∀ p, Bounded d (r p))
    (hs : ∀ p, (r p).sum = M) (S : Finset R) (hm : Minimal (RealTest r) S) :
    S.card ≤ 2 * (probes d).card := by
  obtain ⟨u,hu⟩ := probe_exists hd
  let _ : Nonempty ↥(probes d) := ⟨⟨u,hu⟩⟩
  simpa only [Fintype.card_coe] using
    pair_cover (FinTest d r) S ((reduction hd r h hs S).mp hm)

#print axioms round_down
#print axioms shift
#print axioms finite_iff
#print axioms reduction
#print axioms sharp_upper
end
end TiedFamilies

namespace TiedFamilies
noncomputable section
variable {R : Type}

theorem value_nonneg (l : List ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ value l x := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    change 0 ≤ ⌊(a:ℝ)*x⌋ + value l x
    exact add_nonneg (Int.floor_nonneg.mpr (by positivity)) ih

theorem uniform (r : R → List ℕ) (S : Finset R) (hm : Minimal (RealTest r) S) :
    ∃ M, ∀ p ∈ S, (r p).sum = M := by
  classical
  obtain ⟨z,hz,hlo⟩ := Finset.exists_min_image S (fun p => (r p).sum) hm.1.1
  let A := S.filter (fun p => (r p).sum = (r z).sum)
  have ha : A ⊆ S := Finset.filter_subset _ _
  have hb : Tied (RealTest r) A := by
    refine ⟨⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩,?_⟩
    rintro ⟨p,hp,⟨x,hx⟩,win⟩
    let n : ℤ := value (r p) x + 1
    have hn : 0 < n := by have := value_nonneg (r p) x hx; unfold n; omega
    apply hm.1.2
    refine ⟨p,ha hp,⟨(n:ℝ)+x,by positivity⟩,?_⟩
    intro q hq ne
    change value (r p) (n+x) < value (r q) (n+x)
    rw [shift,shift]
    have hs : (r p).sum = (r z).sum := (Finset.mem_filter.mp hp).2
    by_cases he : (r q).sum = (r z).sum
    · rw [hs,he]
      exact add_lt_add_right (show value (r p) x < value (r q) x from
        win q (Finset.mem_filter.mpr ⟨hq,he⟩) ne) _
    · have hmin : (r z).sum ≤ (r q).sum := hlo q hq
      have hdiff : ((r p).sum : ℤ) + 1 ≤ (r q).sum := by omega
      have gap := mul_le_mul_of_nonneg_right hdiff hn.le
      have hv := value_nonneg (r q) x hx
      have ht : value (r p) x < n := by unfold n; omega
      linarith
  refine ⟨(r z).sum,fun p hp => ?_⟩
  have he : A = S := hm.2 A ha hb
  have hp' : p ∈ A := he.symm ▸ hp
  exact (Finset.mem_filter.mp hp').2

theorem unrestricted_upper {d : ℕ} (hd : 2 ≤ d) (r : R → List ℕ)
    (S : Finset R) (h : ∀ p ∈ S, Bounded d (r p)) (hm : Minimal (RealTest r) S) :
    S.card ≤ 2 * (probes d).card := by
  classical
  obtain ⟨M,hM⟩ := uniform r S hm
  obtain ⟨z,hz⟩ := hm.1.1
  let u := fun p => if p ∈ S then r p else r z
  have hu (p : R) (hp : p ∈ S) : u p = r p := if_pos hp
  have hu' (p : R) : Bounded d (u p) ∧ (u p).sum = M := by
    by_cases hp : p ∈ S
    · rw [hu p hp]
      exact ⟨h p hp,hM p hp⟩
    · dsimp [u]
      rw [if_neg hp]
      exact ⟨h z hz,hM z hz⟩
  have congr (T : Finset R) (ht : T ⊆ S) : Tied (RealTest u) T ↔ Tied (RealTest r) T := by
    have eq : (∃ p, Strict (RealTest u) T p) ↔ (∃ p, Strict (RealTest r) T p) := by
      constructor
      · rintro ⟨p,hp,x,hw⟩
        refine ⟨p,hp,x,?_⟩
        intro q hq ne
        simpa only [RealTest,hu p (ht hp),hu q (ht hq)] using hw q hq ne
      · rintro ⟨p,hp,x,hw⟩
        refine ⟨p,hp,x,?_⟩
        intro q hq ne
        simpa only [RealTest,hu p (ht hp),hu q (ht hq)] using hw q hq ne
    unfold Tied
    rw [eq]
  apply sharp_upper hd u (fun p => (hu' p).1) (fun p => (hu' p).2)
  exact ⟨(congr S (Finset.Subset.refl _)).mpr hm.1,
    fun T ht b => hm.2 T ht ((congr T ht).mp b)⟩
#print axioms uniform
#print axioms unrestricted_upper
end
end TiedFamilies

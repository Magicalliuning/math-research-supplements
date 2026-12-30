import TenPairs

/-!
# A summable local boundary bound, uniform in the length of the inventory

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
No infinite density assumption is needed. The proof only uses guarded
cuts at indices 12 and later.
-/

namespace Sum301.TenPairs
open Sum301.StuckTransfer Sum301.PrefixDensityClosure Sum301.TermDensityDichotomy
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section

def edge (P : ℕ → Prop) (n : ℕ) := (prefSet P n).filter (fun x => ¬ P (x+1))

theorem edge_step (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n : ℕ) :
    (edge P (n+1)).card ≤ (edge P n).card + 11*(rightDef P n).card + 1 := by
  let T := (edge P n).image fun p => 10*p+9
  let S := ((rightDef P n) ×ˢ Finset.range 10).image fun z => 10*z.1+z.2
  let U := (rightDef P n).image fun p => 10*p-1
  have sub : edge P (n+1) ⊆ ((T ∪ S) ∪ U) ∪ {10^(n+1)-1} := by
    intro x hx
    obtain ⟨h,nxt⟩ := Finset.mem_filter.mp hx
    obtain ⟨l,hp⟩ := Finset.mem_filter.mp h
    have lt := Finset.mem_range.mp l
    rw [pow_succ] at lt
    have p : x/10 ∈ prefSet P n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),closed x hp⟩
    by_cases last : x%10 = 9
    · by_cases q : P (x/10+1)
      · by_cases top : x/10+1=10^n
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by rw [pow_succ];omega))
        have bad : x/10+1 ∈ rightDef P n := by
          simp only [rightDef,Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),q⟩,0,by decide,?_⟩
          rwa [show 10*(x/10+1)+0=x+1 by omega]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x/10+1,bad,by omega⟩))
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨x/10,Finset.mem_filter.mpr ⟨p,q⟩,by omega⟩)))
    have bad : x/10 ∈ rightDef P n := by
      simp only [rightDef,Finset.mem_filter]
      refine ⟨p,x%10+1,by omega,?_⟩
      rwa [show 10*(x/10)+(x%10+1)=x+1 by omega]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(x/10,x%10),Finset.mem_product.mpr
      ⟨bad,Finset.mem_range.mpr (by omega)⟩,by change 10*(x/10)+x%10=x;omega⟩
  have t : T.card ≤ (edge P n).card := Finset.card_image_le
  have s : S.card ≤ (rightDef P n).card*10 := Finset.card_image_le.trans
    (by rw [Finset.card_product,Finset.card_range])
  have u : U.card ≤ (rightDef P n).card := Finset.card_image_le
  have b := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add t s)) u)) (Finset.card_singleton _).le))
  omega

theorem first_edge (P : ℕ → Prop) {x d : ℕ} (here : P x) (gone : ¬P (x+d)) :
    ∃ r < d, P (x+r) ∧ ¬P (x+r+1) := by
  induction d with
  | zero => exact (gone here).elim
  | succ d ih =>
    by_cases pre : P (x+d)
    · exact ⟨d,by omega,pre,gone⟩
    obtain ⟨r,l,h⟩ := ih pre
    exact ⟨r,by omega,h⟩

theorem force {a : ℕ → ℕ} (cut : Guarded a 12) {x d : ℕ} (hx : 0<x)
    (hd : d ≠ 0) (dl : d < 10) (p : postSeedPref a (10*x+d)) : ∃ i, a i=x := by
  obtain ⟨i,hi,w,e⟩ := p
  rw [Nat.add_comm (10*x),Nat.digits_add 10 (by decide) d x dl (Or.inl hd),
      List.reverse_cons,List.append_assoc] at e
  obtain ⟨j,_,h⟩ := cut i hi x d w hx hd e.symm
  exact ⟨j,h⟩

theorem shift_loss {a : ℕ → ℕ} (cut : Guarded a 12) (n d : ℕ) :
    H a n ≤ (starts a n d).card + 12 + (d+1) +
      (rightDef (postSeedPref a) n).card + (edge (postSeedPref a) n).card*(d+1) := by
  let P := postSeedPref a
  let U := (starts a n d) ∪ (Finset.range 12).image a ∪ Finset.Ico (10^n-(d+1)) (10^n)
  let V := (rightDef P n).image fun y => y-(d+1)
  let T := ((edge P n) ×ˢ Finset.range (d+1)).image fun z => z.1-z.2
  have sub : termsBelow a n ⊆ (U ∪ V) ∪ T := by
    intro x hx
    obtain ⟨l,i,e⟩ := Finset.mem_filter.mp hx
    have xl := Finset.mem_range.mp l
    by_cases k : x ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ k)
    have late : 12 ≤ i := by
      by_contra! s
      exact k (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr s,e⟩)))
    have px : P x := ⟨i,late,by rw [e]⟩
    have small : x+(d+1)<10^n := by
      by_contra! b
      exact k (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,xl⟩))
    by_cases present : P (x+(d+1))
    · have rd : x+(d+1) ∈ rightDef P n := by
        simp only [rightDef,Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,present⟩,1,by decide,?_⟩
        intro haveChild
        have hit := force cut (by omega : 0 < x+(d+1)) (by decide : 1 ≠ 0) (by decide) haveChild
        exact k (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hx,hit⟩)))
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x+(d+1),rd,by omega⟩))
    obtain ⟨r,hr,py,absent⟩ := first_edge P px present
    have mem : x+r ∈ edge P n := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),py⟩,absent⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x+r,r), Finset.mem_product.mpr
      ⟨mem,Finset.mem_range.mpr hr⟩,by change x+r-r=x;omega⟩)
  have v : V.card ≤ (rightDef P n).card := Finset.card_image_le
  have t : T.card ≤ (edge P n).card*(d+1) := Finset.card_image_le.trans
    (by rw [Finset.card_product,Finset.card_range])
  have u : U.card ≤ (starts a n d).card+12+(d+1) := by
    unfold U
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans (Finset.card_range _).le) _)) ?_)
    rw [Nat.card_Ico]
    omega
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add u v)) t))

def budget (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  153*A a n + 13*(edge (postSeedPref a) n).card + 26

/-- The entire short-pair deficit is paid for by a single contracting
potential. The units of comparison are absolute value cutoffs. -/
theorem budget_step {a : ℕ → ℕ} (cut : Guarded a 12) (n : ℕ) :
    budget a (n+1) + 10*H a n ≤ 10*budget a n + pairs a n := by
  let P := postSeedPref a
  let R := (rightDef P n).card
  let B := (edge P n).card
  have every (d : ℕ) (hd : d ∈ Finset.range 10) :
      H a n ≤ (starts a n d).card+(22+R+10*B) := by
    have lt := Finset.mem_range.mp hd
    have h := shift_loss cut n d
    change H a n ≤ _ + 12 + (d+1) + R + B*(d+1) at h
    have b := Nat.mul_le_mul_left B (show d+1 ≤ 10 by omega)
    omega
  have sum := Finset.sum_le_sum every
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  have e := edge_step P (pref_closed a) n
  have r := A_succ_add_R_le P (pref_closed a) n
  change (edge P (n+1)).card ≤ B+11*R+1 at e
  change A a (n+1) + R ≤ 10*A a n at r
  change 10*H a n ≤ pairs a n+10*(22+R+10*B) at sum
  change 153*A a (n+1)+13*(edge P (n+1)).card+26+10*H a n ≤
    10*(153*A a n+13*B+26)+pairs a n
  omega

theorem budget_zero (a : ℕ → ℕ) : budget a 0 ≤ 192 := by
  have h : A a 0 ≤ 1 := (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_range,pow_zero])
  have e : (edge (postSeedPref a) 0).card ≤ A a 0 := Finset.card_filter_le _ _
  unfold budget
  omega

end
end Sum301.TenPairs

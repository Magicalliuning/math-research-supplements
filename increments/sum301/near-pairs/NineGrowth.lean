import NineCounter

/-!
# A sharpness example for the length of the near-pair test

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The stream has exactly the seed used in A301743 and obeys every guarded
cut after it. It is not required to reproduce its adjacent sums.
-/

namespace Sum301.NineCounter
open Sum301.TermDensityDichotomy Sum301.TenPairs
open scoped Classical
noncomputable section

def words (n : ℕ) := (Finset.range (10^n)).filter Safe
def total (n : ℕ) := (words n).card
def nine (n : ℕ) := ∑ d ∈ Finset.range 9, (starts stream n d).card

theorem word_mono (n : ℕ) : total n ≤ total (n+1) := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨l,h⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp l).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))),h⟩

/-- Pad by a zero or append a nonzero digit and a zero. -/
theorem grow (n : ℕ) : total (n+1) + 9*total n ≤ total (n+2) := by
  let U := (words (n+1)).image (fun x => 10*x)
  let T := Finset.Icc 1 9 ×ˢ words n
  let f := fun z : ℕ × ℕ => 100*z.2+10*z.1
  let V := T.image f
  have cu : U.card = total (n+1) :=
    Finset.card_image_of_injective _ (by intro x y e;exact Nat.eq_of_mul_eq_mul_left (by decide : 0<10) e)
  have inj : Set.InjOn f T := by
    rintro ⟨d,x⟩ p ⟨e,y⟩ q eq
    have a : d ∈ Finset.Icc 1 9 := (Finset.mem_product.mp p).1
    have b : e ∈ Finset.Icc 1 9 := (Finset.mem_product.mp q).1
    obtain ⟨_,h⟩ := Finset.mem_Icc.mp a
    obtain ⟨_,k⟩ := Finset.mem_Icc.mp b
    change 100*x+10*d=100*y+10*e at eq
    exact Prod.ext (by change d=e;omega) (by change x=y;omega)
  have cv : V.card = 9*total n := by
    unfold V
    rw [Finset.card_image_of_injOn inj]
    unfold T
    rw [Finset.card_product,Nat.card_Icc]
    rfl
  have dis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro z hz hh
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨d,y⟩,hy,e⟩ := Finset.mem_image.mp hh
    have dx : x%10=0 := (Finset.mem_filter.mp hx).2.2
    have have_d : d ∈ Finset.Icc 1 9 := (Finset.mem_product.mp hy).1
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp have_d
    change 100*y+10*d=10*x at e
    omega
  have sub : U ∪ V ⊆ words (n+2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨l,p⟩ := Finset.mem_filter.mp hx
      have small : 10*x < 10^(n+2) := by
        rw [pow_succ' 10 (n+1)]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp l) (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,pad p⟩
    obtain ⟨⟨d,y⟩,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hd,q⟩ := Finset.mem_product.mp hy
    have t : d ≤ 9 := (Finset.mem_Icc.mp hd).2
    obtain ⟨l,p⟩ := Finset.mem_filter.mp q
    have r : y < 10^n := Finset.mem_range.mp l
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,append_digit p (by omega : d<10)⟩
    change 100*y+10*d < 10^(n+2)
    rw [pow_add]
    norm_num
    omega
  rw [←cu,←cv,← Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card sub

theorem four (n : ℕ) : 109*total n ≤ total (n+4) := by
  have v := word_mono n
  have a := grow n
  have b := grow (n+1)
  have c := grow (n+2)
  change total (n+2)+9*total (n+1) ≤ total (n+3) at b
  change total (n+3)+9*total (n+2) ≤ total (n+4) at c
  omega

theorem exponentially_many (r : ℕ) : 109^r ≤ total (4*r) := by
  induction r with
  | zero =>
    have h : 0 ∈ words 0 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by decide),bare_zero,rfl⟩
    rw [pow_zero,Nat.mul_zero]
    exact Finset.card_pos.mpr ⟨0,h⟩
  | succ r ih =>
    rw [pow_succ',Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ ih).trans (four _)

theorem many_hits {n : ℕ} (hn : 0 < n) : total n ≤ H stream n := by
  let f := fun x : ℕ => if x=0 then 1 else x
  have inj : Set.InjOn f (words n) := by
    intro x hx y hy e
    have a := (Finset.mem_filter.mp hx).2.2
    have b := (Finset.mem_filter.mp hy).2.2
    unfold f at e
    split_ifs at e <;> omega
  have sub : (words n).image f ⊆ termsBelow stream n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,p⟩ := Finset.mem_filter.mp hy
    unfold f
    split
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.one_lt_pow hn.ne' (by decide)),
        0, by rw [old (by decide)];rfl⟩
    · exact Finset.mem_filter.mpr ⟨l,occurs p (by omega)⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at h
  exact h

theorem few (n : ℕ) : nine n ≤ 216 := by
  let E := (Finset.range 12).image initial
  have card : E.card ≤ 12 := Finset.card_image_le.trans (Finset.card_range _).le
  have lim (d : ℕ) (hd : d ∈ Finset.range 9) : (starts stream n d).card ≤ 24 := by
    have lt := Finset.mem_range.mp hd
    have sub : starts stream n d ⊆ E ∪ E.image (fun y => y-(d+1)) := by
      intro x hx
      obtain ⟨p,j,e⟩ := Finset.mem_filter.mp hx
      obtain ⟨_,i,g⟩ := Finset.mem_filter.mp p
      rcases lt_or_ge i 12 with l|l
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr l,(old l).symm.trans g⟩)
      rcases lt_or_ge j 12 with b|b
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨stream j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr b,(old b).symm⟩,by omega⟩)
      have a1 := (extra l).1.2
      have a2 := (extra b).1.2
      omega
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card)))
  exact (Finset.sum_le_sum lim).trans (by simp)

theorem arbitrarily_small (L N : ℕ) :
    ∃ n ≥ N, L*10^n*nine n ≤ (H stream n)^2 := by
  let r := 216*L*10000+N+1
  refine ⟨4*r,by unfold r;omega,?_⟩
  have h := (exponentially_many r).trans (many_hits (by unfold r;omega))
  have g (j : ℕ) : (10000+j)*10000^j ≤ 10000*(109^2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (10000+j)*10000^j*(109^2) := by
          rw [pow_succ]
          nlinarith only [Nat.zero_le (10000^j),Nat.zero_le (j*10000^j)]
        _ ≤ 10000*(109^2)^j*(109^2) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ (109^2) j,Nat.mul_assoc]
  have le : 216*L*10000 ≤ 10000+r := by unfold r;omega
  calc
    L*10^(4*r)*nine (4*r) ≤ L*10^(4*r)*216 := Nat.mul_le_mul_left _ (few _)
    _ ≤ (109^2)^r := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10000)
      rw [pow_mul 10]
      change 10000*(L*10000^r*216) ≤ _
      have t := (Nat.mul_le_mul_right (10000^r) le).trans (g r)
      rw [show 10000*(L*10000^r*216) = 216*L*10000*10000^r by ring]
      exact t
    _ = (109^r)^2 := by rw [←pow_mul,Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h _

end
end Sum301.NineCounter

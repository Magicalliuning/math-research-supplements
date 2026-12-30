import PairLimit
import HarmonicLogDensity

/-!
# The reciprocal mass of a decimal shell has an unconditional limit

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
We retain the finite post-seed dictionary cutoff convention of
PrefixDensityClosure. The estimates compare actual values with that
dictionary using a summable error. No density hypothesis is needed.
-/

namespace Sum301.HarmonicShell
open OMA.S_oeis_a301743 Sum301.TenPairs Sum301.TermDensityDichotomy
open Sum301.StuckTransfer Sum301.PrefixDensityClosure
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open Filter Topology
open scoped Classical
noncomputable section

def shell (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.Ico (10^n) (10^(n+1))).filter P

def mass (P : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ x ∈ shell P n, (1:ℝ)/(x:ℝ)

def limit (P : ℕ → Prop) : ℝ := ⨅ n : ℕ, mass P n

theorem mem {P : ℕ → Prop} {n x : ℕ} : x ∈ shell P n ↔
    (10^n ≤ x ∧ x < 10^(n+1)) ∧ P x := by
  simp only [shell,Finset.mem_filter,Finset.mem_Ico]

theorem antitone_mass (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) :
    Antitone (mass P) := by
  apply antitone_nat_of_succ_le
  intro n
  let f := fun x : ℕ => (x/10,x%10)
  let w := fun p : ℕ × ℕ => (1:ℝ)/(10*(p.1:ℝ))
  have inj : Set.InjOn f (shell P (n+1)) := by
    intro x _ y _ eq
    have a : x/10=y/10 := congrArg Prod.fst eq
    have b : x%10=y%10 := congrArg Prod.snd eq
    omega
  have sub : (shell P (n+1)).image f ⊆ shell P n ×ˢ Finset.range 10 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨lo,hi⟩,px⟩ := mem.mp hx
    rw [pow_succ 10 n] at lo
    rw [pow_succ 10 (n+1)] at hi
    exact Finset.mem_product.mpr ⟨mem.mpr ⟨⟨(Nat.le_div_iff_mul_le (by decide : 0<10)).mpr lo,
      (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hi⟩,closed x px⟩,
      Finset.mem_range.mpr (Nat.mod_lt x (by decide))⟩
  calc
    mass P (n+1) ≤ ∑ p ∈ (shell P (n+1)).image f, w p := by
      rw [Finset.sum_image inj]
      refine Finset.sum_le_sum ?_
      intro x hx
      have b := (mem.mp hx).1.1
      rw [pow_succ 10 n] at b
      have pos : 0 < x/10 := lt_of_lt_of_le (by positivity : 0 < 10^n)
        ((Nat.le_div_iff_mul_le (by decide : 0<10)).mpr b)
      change (1:ℝ)/(x:ℝ) ≤ 1/(10*((x/10:ℕ):ℝ))
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show 10*(x/10) ≤ x by omega))
    _ ≤ ∑ p ∈ shell P n ×ˢ Finset.range 10, w p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w;positivity)
    _ = mass P n := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro x _
      change (∑ _y ∈ Finset.range 10, (1:ℝ)/(10*(x:ℝ))) = (1:ℝ)/(x:ℝ)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      rw [one_div,mul_inv_rev,one_div]
      ring

theorem mass_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ mass P n :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem mass_limit (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) :
    Tendsto (mass P) atTop (𝓝 (limit P)) := by
  apply tendsto_atTop_ciInf (antitone_mass P closed)
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact mass_nonneg P n

theorem compare (P Q : ℕ → Prop) (n : ℕ) :
    mass P n ≤ mass Q n + ((shell P n \ shell Q n).card:ℝ)/10^n := by
  let S := shell P n \ shell Q n
  have sb : shell P n ⊆ shell Q n ∪ S := by
    intro x hx
    by_cases h : x ∈ shell Q n
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have dis : Disjoint (shell Q n) S := by
    rw [Finset.disjoint_left]
    exact fun _ h g => (Finset.mem_sdiff.mp g).2 h
  calc
    _ ≤ ∑ x ∈ shell Q n ∪ S, (1:ℝ)/(x:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => by positivity)
    _ ≤ mass Q n + ∑ _x ∈ S, (1:ℝ)/10^n := by
      rw [Finset.sum_union dis]
      refine add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro x hx
      have h := (mem.mp (Finset.mem_sdiff.mp hx).1).1.1
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      change mass Q n + (S.card:ℝ)*(1/10^n) = mass Q n + (S.card:ℝ)/10^n
      ring

theorem compare_hits {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    |mass (Set.range a) n - mass (postSeedPref a) n| ≤ 20*(chargeAt a (n+1):ℝ) := by
  let P := postSeedPref a
  let Q := Set.range a
  have early : shell Q n \ shell P n ⊆ (Finset.range 12).image a := by
    intro x hx
    obtain ⟨s,t⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨l,i,e⟩ := mem.mp s
    have lt : i < 12 := by
      by_contra! h
      exact t (mem.mpr ⟨l,i,h,by rw [e]⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lt,e⟩
  have dead : shell P n \ shell Q n ⊆ rightDef P (n+1) := by
    intro x hx
    obtain ⟨s,t⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨l,p⟩ := mem.mp s
    have pos : 0 < x := lt_of_lt_of_le (by positivity) l.1
    simp only [rightDef,Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.2,p⟩,1,by decide,?_⟩
    intro ext
    exact t (mem.mpr ⟨l,guarded_nz_ext_implies_mem_range ha pos
      (by decide : 1≤1) (by decide) ext⟩)
  have small : (shell Q n \ shell P n).card ≤ 12 :=
    (Finset.card_le_card early).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have sparse : (shell P n \ shell Q n).card ≤ R a (n+1) := Finset.card_le_card dead
  have bound (k : ℕ) (hk : k ≤ 12 + R a (n+1)) :
      (k:ℝ)/10^n ≤ 20*(chargeAt a (n+1):ℝ) := by
    have c : k ≤ 2*spent a (n+1) := by unfold spent;omega
    have b : (k:ℝ) ≤ 2*(spent a (n+1):ℝ) := by exact_mod_cast c
    unfold chargeAt
    push_cast
    rw [pow_succ]
    field_simp
    linarith
  have u := (compare Q P n).trans (add_le_add le_rfl (bound _ (small.trans (Nat.le_add_right _ _))))
  have v := (compare P Q n).trans (add_le_add le_rfl (bound _ (sparse.trans (Nat.le_add_left _ _))))
  change |mass Q n - mass P n| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem hits_limit {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Tendsto (mass (Set.range a)) atTop (𝓝 (limit (postSeedPref a))) := by
  have t := mass_limit (postSeedPref a) (pref_closed a)
  have zero : Tendsto (fun n : ℕ => 20*(chargeAt a (n+1):ℝ)) atTop (𝓝 0) := by
    have h := (summable_charge ha).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,mul_zero] using h.const_mul (20:ℝ)
  have lo := t.sub zero
  have hi := t.add zero
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro n
    have e := (abs_le.mp (compare_hits ha n)).1
    dsimp only
    linarith
  · intro n
    have e := (abs_le.mp (compare_hits ha n)).2
    dsimp only
    linarith

theorem cumulative (P : ℕ → Prop) (N : ℕ) :
    (∑ n ∈ Finset.range N, mass P n) =
      ∑ x ∈ (Finset.Ico 1 (10^N)).filter P, (1:ℝ)/(x:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have u : Finset.Ico 1 (10^(n+1)) = Finset.Ico 1 (10^n) ∪ Finset.Ico (10^n) (10^(n+1)) := by
      have a : 0 < 10^n := by positivity
      have b := Nat.pow_le_pow_right (by decide : 0<10) (Nat.le_succ n)
      ext x
      simp only [Finset.mem_Ico,Finset.mem_union]
      omega
    have d : Disjoint ((Finset.Ico 1 (10^n)).filter P) ((Finset.Ico (10^n) (10^(n+1))).filter P) := by
      rw [Finset.disjoint_left]
      intro x p q
      exact (Finset.mem_Ico.mp (Finset.mem_filter.mp p).1).2.not_ge
        (Finset.mem_Ico.mp (Finset.mem_filter.mp q).1).1
    rw [Finset.sum_range_succ,ih,u,Finset.filter_union,Finset.sum_union d]
    rfl

theorem log_limit {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ *
      ∑ x ∈ (Finset.Ico 1 (10^n)).filter (fun x => ∃ i, a i=x), (1:ℝ)/(x:ℝ))
      atTop (𝓝 (limit (postSeedPref a))) := by
  have h := (hits_limit ha).cesaro
  exact h.congr' (Eventually.of_forall fun n => congrArg (fun y : ℝ => (n:ℝ)⁻¹*y)
    (cumulative (Set.range a) n))

end
end Sum301.HarmonicShell

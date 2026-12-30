import Blocks
import Mathlib.Tactic.IntervalCases

/-!
A single square-suffix test at each level of the ternary decoder.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/

namespace ActiveCuts
open DenseGap

def nextWidth (k : ℕ) := 2*k+2
def Full (Y k : ℕ) : Prop := ∀ i<k, 1≤Y/3^i%3
def Hit (Y a : ℕ) : Prop := ∃ z : ℕ, Y%3^a=z^2
def Live (Y k a : ℕ) : Prop := a≤k ∧ 2*k+4<3*a ∧ Hit Y a
def State (Y k a : ℕ) : Prop := Live Y k a ∨ (a=0 ∧ ∀ b, ¬Live Y k b)

variable {Y k h a b c z y : ℕ}

theorem transfer (hd : Full Y k) (hk : a≤k) (he : Y%3^a=z^2) :
    Dense a z := by
  intro i hi
  have hh : 3^i*3∣3^a := by rw [←pow_succ];exact pow_dvd_pow _ hi
  rw [←he,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd Y hh,
    Nat.mod_mul_right_div_self]
  exact hd i (by omega)

theorem nested (hd : Full Y k) (ha : 0<a) (hab : a<b) (hb : b≤k)
    (he : Y%3^a=y^2) (hf : Y%3^b=z^2) :
    3*a≤b+2 ∨ b=2*a ∧ z+y=3^a := by
  apply suffix (transfer hd hb hf) (by rw [←hf];exact Nat.mod_lt _ (by positivity)) ha hab
  rw [←hf,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hab.le),he]

theorem separated (hd : Full Y k) (ha : Live Y k a) (hb : Live Y k b) : a=b := by
  obtain ⟨h1,h2,y,he⟩ := ha
  obtain ⟨h3,h4,z,hf⟩ := hb
  rcases lt_trichotomy a b with hh|hh|hh
  · have := nested hd (by omega) hh h3 he hf;omega
  · exact hh
  · have := nested hd (by omega) hh h1 hf he;omega

theorem cover (Y k : ℕ) : ∃ a, State Y k a := by
  by_cases h : ∃ a, Live Y k a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,.inl ha⟩
  exact ⟨0,.inr ⟨rfl,fun a ha => h ⟨a,ha⟩⟩⟩

theorem unique (hd : Full Y k) (ha : State Y k a) (hb : State Y k b) : a=b := by
  rcases ha with ha|⟨rfl,ha⟩ <;> rcases hb with hb|⟨rfl,hb⟩
  · exact separated hd ha hb
  · exact (hb a ha).elim
  · exact (ha b hb).elim
  · rfl

theorem exact_test (hd : Full Y k) (hs : State Y k a) (hl : nextWidth k≤h) :
    3*a≤h+2 ↔ ∀ i≤k, Hit Y i → 3*i≤h+2 ∨ h=2*i := by
  unfold nextWidth at hl
  constructor
  · intro ht i hi he
    by_cases hu : 2*k+4<3*i
    · have hh : State Y k i := .inl ⟨hi,hu,he⟩
      have := unique hd hs hh
      omega
    omega
  · intro ht
    rcases hs with ⟨h1,_,ha⟩|⟨rfl,_⟩
    · have := ht a h1 ha;omega
    omega

theorem screen (hd : Full Y h) (hs : State Y k a) (hl : nextWidth k≤h)
    (hh : Hit Y h) : 3*a≤h+2 := by
  apply (exact_test (fun i hi => hd i (by unfold nextWidth at hl;omega)) hs hl).mpr
  unfold nextWidth at hl
  rintro i hi ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hh
  by_cases h0 : 0<i
  · have := nested hd h0 (by omega : i<h) le_rfl hy hz;omega
  omega

theorem move (hd : Full Y (nextWidth k)) (ha : Live Y k a)
    (hb : Live Y (nextWidth k) b) (he : Y%3^a=y^2) (hf : Y%3^b=z^2) :
    b=2*a ∧ z+y=3^a := by
  obtain ⟨h1,h2,_⟩ := ha
  obtain ⟨h3,h4,_⟩ := hb
  unfold nextWidth at h3 h4
  exact (nested hd (by omega) (by omega : a<b) h3 he hf).resolve_left (by omega)

end ActiveCuts

namespace ActiveCuts
open DenseGap
variable {Y Z k a b c y z : ℕ}

theorem local_hit (he : Y%3^k=Z%3^k) (h : a≤k) :
    Hit Y a ↔ Hit Z a := by
  have hh : Y%3^a=Z%3^a := by
    rw [←Nat.mod_mod_of_dvd Y (pow_dvd_pow _ h),he,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ h)]
  unfold Hit
  rw [hh]

theorem local_state (he : Y%3^k=Z%3^k) (h : State Y k a) : State Z k a := by
  rcases h with ⟨h1,h2,h3⟩|⟨rfl,h⟩
  · exact .inl ⟨h1,h2,(local_hit he h1).mp h3⟩
  · refine .inr ⟨rfl,?_⟩
    rintro i ⟨hi,h1,h2⟩
    exact h i ⟨hi,h1,(local_hit he hi).mpr h2⟩

theorem near (hk : 5≤a) (hy : Y%3^a=y^2) (hp : 0<y) (he : z+y=3^a) :
    9*3^a<10*z ∧ z<3^a := by
  have ht : 243≤(3:ℕ)^a := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
  have hs := Nat.mod_lt Y (by positivity : 0<(3:ℕ)^a)
  rw [hy] at hs
  have h1 : 10*y<3^a := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith
  omega

theorem live_pos (hd : Full Y k) (ha : Live Y k a) (he : Y%3^a=y^2) : 0<y := by
  obtain ⟨h1,h2,_⟩ := ha
  have ht := transfer hd h1 he 0 (by omega)
  by_contra! hh
  have : y=0 := by omega
  rw [this] at ht
  simp at ht

theorem no_three (hd : Full Y (nextWidth (nextWidth k)))
    (ha : Live Y k a) (hb : Live Y (nextWidth k) b)
    (hc : Live Y (nextWidth (nextWidth k)) c) : False := by
  have h1 : Full Y (nextWidth k) := fun i hi => hd i (by unfold nextWidth at *;omega)
  have h0 : Full Y k := fun i hi => h1 i (by unfold nextWidth;omega)
  obtain ⟨u,hu⟩ := ha.2.2
  obtain ⟨v,hv⟩ := hb.2.2
  obtain ⟨w,hw⟩ := hc.2.2
  have h2 := move h1 ha hb hu hv
  have h3 := move hd hb hc hv hw
  have h4 : 5≤a := by have := ha.1;have := ha.2.1;omega
  have h5 := near h4 hu (live_pos h0 ha hu) h2.2
  have h6 := near (by omega : 5≤b) hv (live_pos h1 hb hv) h3.2
  have h7 := reflected h6 h3.2 h5
  have h8 := transfer hd hc.1 hw (b+a-1) (by omega)
  omega

def Allowed (a b : ℕ) := a=0 ∨ b=0 ∨ b=2*a

theorem step_state (hd : Full Y (nextWidth k)) (ha : State Y k a)
    (hb : State Y (nextWidth k) b) : Allowed a b := by
  rcases ha with ha|⟨rfl,_⟩
  · rcases hb with hb|⟨rfl,_⟩
    · obtain ⟨u,hu⟩ := ha.2.2
      obtain ⟨v,hv⟩ := hb.2.2
      exact .inr (.inr (move hd ha hb hu hv).1)
    exact .inr (.inl rfl)
  exact .inl rfl

theorem reset (hd : Full Y (nextWidth (nextWidth k)))
    (ha : State Y k a) (hb : State Y (nextWidth k) b)
    (hc : State Y (nextWidth (nextWidth k)) c) : a=0 ∨ b=0 ∨ c=0 := by
  rcases ha with ha|⟨rfl,_⟩
  · rcases hb with hb|⟨rfl,_⟩
    · rcases hc with hc|⟨rfl,_⟩
      · exact (no_three hd ha hb hc).elim
      exact .inr (.inr rfl)
    exact .inr (.inl rfl)
  exact .inl rfl

end ActiveCuts

namespace ActiveCuts

theorem cube {a : ℕ} (ha : a%3=1) (k : ℕ) :
    a^(3^k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => simpa only [pow_zero,zero_add,pow_one] using (show a ≡ 1 [MOD 3] from ha)
  | succ k ih =>
    let b := a^(3^k)
    have hu : b%3=1 := ih.of_dvd (dvd_pow_self 3 (by omega : k+1≠0))
    have hh : 3∣b^2+b+1 := by
      have hb : b^2%3=1 := by rw [Nat.pow_mod,hu]
      omega
    rw [pow_succ 3 k,pow_mul]
    change b^3 ≡ 1 [MOD 3^(k+1+1)]
    rw [Nat.modEq_iff_dvd,pow_succ 3 (k+1)]
    have h1 : ((3^(k+1):ℕ):ℤ) ∣ 1-(b:ℤ) := by
      simpa using (Nat.modEq_iff_dvd.mp (show b ≡ 1 [MOD 3^(k+1)] from ih))
    have h2 : (3:ℤ)∣(b:ℤ)^2+b+1 := by exact_mod_cast hh
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow b,
      show (1:ℤ)-(b:ℤ)^3=(1-b)*((b:ℤ)^2+b+1) by ring]
    exact mul_dvd_mul h1 h2

theorem square_unit {M : ℕ} (hm : M%3=1) (k : ℕ) :
    ∃ t : ℕ, t^2 ≡ M [MOD 3^k] := by
  have ho : (3:ℕ)^k%2=1 := by rw [Nat.pow_mod];simp
  refine ⟨M^((3^k+1)/2),?_⟩
  rw [←pow_mul,show (3^k+1)/2*2=3^k+1 by omega,pow_succ]
  have hh := ((cube hm k).of_dvd (pow_dvd_pow 3 (by omega : k≤k+1))).mul_right M
  rwa [one_mul] at hh

def family (k : ℕ) := 3^k-86
def original (k : ℕ) := 9*((3^(k-2)-19)/2)

variable {k i : ℕ}

theorem family_step (hk : 5≤k) :
    family (k+1)=family k+3^k*2 := by
  have hp : 243≤(3:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
  unfold family
  rw [pow_succ]
  omega

theorem family_mod (hi : 5≤i) (hk : i≤k) :
    family k%3^i=family i := by
  have hp : 243≤(3:ℕ)^i := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi
  have hq := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
  have he : family i ≡ family k [MOD 3^i] := by
    apply Nat.modEq_iff_dvd.mpr
    unfold family
    push_cast [Nat.cast_sub (show 86≤(3:ℕ)^i by omega),Nat.cast_sub (show 86≤(3:ℕ)^k by omega)]
    rw [sub_sub_sub_cancel_right]
    exact dvd_sub (pow_dvd_pow _ hk) (dvd_refl _)
  exact (show family k%3^i=family i%3^i from he.symm).trans
    (Nat.mod_eq_of_lt (by unfold family;omega))

theorem family_full (hk : 5≤k) : Full (family k) k := by
  induction k, hk using Nat.le_induction with
  | base => unfold Full;decide +kernel
  | succ k hk ih =>
    intro i hi
    by_cases he : i=k
    · subst i
      rw [family_step hk,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (show family k<3^k by
          have : 0<(3:ℕ)^k := by positivity
          unfold family;omega)]
      decide
    have ht : 3^i*3∣3^k := by rw [←pow_succ];exact pow_dvd_pow _ (by omega)
    have hh := ih i (by omega)
    rw [←family_mod hk (show k≤k+1 by omega),←Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ ht,Nat.mod_mul_right_div_self] at hh
    exact hh

theorem family_miss (hk : 5≤k) : ¬∃ z : ℕ, family k=z^2 := by
  have hp : 243≤(3:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
  have ht : 3^k%16=1 ∨ 3^k%16=3 ∨ 3^k%16=9 ∨ 3^k%16=11 := by
    clear hk hp
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      omega
  rintro ⟨z,hz⟩
  have hh : z^2%16=0 ∨ z^2%16=1 ∨ z^2%16=4 ∨ z^2%16=9 := by
    have := Nat.mod_lt z (by decide : 0<16)
    rw [Nat.pow_mod]
    interval_cases z%16 <;> decide
  unfold family at hz
  omega

theorem family_empty (hk : 6≤k) : State (family k) k 0 := by
  refine .inr ⟨rfl,?_⟩
  rintro i ⟨h1,h2,h3⟩
  have hi : 5≤i := by omega
  unfold Hit at h3
  rw [family_mod hi h1] at h3
  exact family_miss hi h3

theorem family_arithmetic (hk : 6≤k) :
    2*family k+1=2*original k+3^k ∧ 3^(k-1)≤original k ∧ 2*original k<3^k ∧
    (∃ x : ℕ, x^2 ≡ original k [MOD 3^k]) ∧ (∃ y : ℕ, y^2 ≡ family k [MOD 3^k]) := by
  have ho : (3:ℕ)^(k-2)%2=1 := by rw [Nat.pow_mod];simp
  have hd : 3∣3^(k-2) := dvd_pow_self _ (by omega)
  have hp : 81≤(3:ℕ)^(k-2) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 4≤k-2 by omega)
  have he : (3:ℕ)^k=3^(k-2)*9 := by
    rw [show (9:ℕ)=3^2 by decide,←pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
  have hf : (3:ℕ)^(k-1)=3^(k-2)*3 := by rw [←pow_succ,show k-2+1=k-1 by omega]
  unfold family original
  have hq : ((3^(k-2)-19)/2)%3=1 := by omega
  obtain ⟨t,ht⟩ := square_unit hq k
  refine ⟨by omega,by omega,by omega,⟨3*t,?_⟩,square_unit (by omega) k⟩
  rw [mul_pow]
  exact ht.mul_left 9

end ActiveCuts

namespace ActiveCuts
open DenseGap

def width (j : ℕ) := 8*2^j-2

theorem base (j : ℕ) : 6≤width j := by
  have hp : 1≤(2:ℕ)^j := by exact Nat.one_le_pow _ _ (by decide)
  unfold width;omega

theorem width_step (j : ℕ) : width (j+1)=nextWidth (width j) := by
  have hp := base j
  unfold width nextWidth at *
  rw [pow_succ];omega

theorem interval_cover {L : ℕ} (h : 6≤L) :
    ∃ j, width j≤L ∧ L<width (j+1) := by
  have hu (j : ℕ) : j+6≤width j := by
    induction j with
    | zero => decide
    | succ j ih => rw [width_step];unfold nextWidth;omega
  suffices ∀ m t : ℕ, width m≤L → L<width m+t+1 →
      ∃ j, width j≤L ∧ L<width (j+1) from this 0 L h (by have := hu 0;omega)
  intro m t
  induction t generalizing m with
  | zero =>
    intro hl hr
    have hx := width_step m
    unfold nextWidth at hx
    exact ⟨m,hl,by omega⟩
  | succ t ih =>
    intro hl hr
    by_cases ha : L<width (m+1)
    · exact ⟨m,hl,ha⟩
    have hx := width_step m
    unfold nextWidth at hx
    exact ih (m+1) (by omega) (by omega)

/-- Besides the first three length ranges it suffices to start at zero,
then follow at most two nonzero states before the proposed final length. -/
def Region (Y L : ℕ) : Prop :=
  L<62 ∨ ∃ j : ℕ, State Y (width j) 0 ∧
    (width (j+1)≤L ∧ L<width (j+2) ∨
    ∃ a, Live Y (width (j+1)) a ∧ 3*a≤L+2 ∧
      (width (j+2)≤L ∧ L<width (j+3) ∨
       Live Y (width (j+2)) (2*a) ∧ 6*a≤L+2 ∧ width (j+3)≤L ∧ L<width (j+4)))

theorem regions {Y L : ℕ} (hd : Full Y L) (hh : Hit Y L) : Region Y L := by
  by_cases h : L<62
  · exact .inl h
  obtain ⟨m,hm,hL⟩ := interval_cover (show 6≤L by omega)
  have hv : 3≤m := by
    by_contra! hn
    interval_cases m <;> simp [width] at hL <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hv
  have h3 := width_step (j+2)
  have h2 := width_step (j+1)
  have h1 := width_step j
  have hi : width (j+2)≤L := by
    apply le_trans _ hm
    change width (j+2)≤width (j+2+1)
    rw [h3];unfold nextWidth;omega
  have hg : Full Y (nextWidth (width (j+1))) := by
    rw [←h2];exact fun i ht => hd i (lt_of_lt_of_le ht hi)
  right
  obtain ⟨c,hc⟩ := cover Y (width (j+2))
  rcases hc with hc|hc
  · have hz : 3*c≤L+2 := screen hd (.inl hc) (h3 ▸ hm) hh
    obtain ⟨b,hb⟩ := cover Y (width (j+1))
    rcases hb with hb|hb
    · have hy : 3*b≤L+2 := screen hd (.inl hb) (h2 ▸ hi) hh
      have he := step_state hg (a:=b) (b:=c) (.inl hb) (by rw [←h2];exact .inl hc)
      have he' : c=2*b := by
        have := hc.2.1
        have := hb.2.1
        unfold Allowed at he
        omega
      have hs : State Y (width j) 0 := by
        refine .inr ⟨rfl,fun a ha => ?_⟩
        apply no_three (b:=b) (c:=c) _ ha
        · rw [←h1];exact hb
        · rw [←h1,←h2];exact hc
        · rw [←h1,←h2];exact fun i ht => hd i (lt_of_lt_of_le ht hi)
      exact ⟨j,hs,.inr ⟨b,hb,hy,.inr ⟨he' ▸ hc,by omega,hm,hL⟩⟩⟩
    · exact ⟨j+1,.inr ⟨rfl,hb.2⟩,.inr ⟨c,hc,hz,.inl ⟨hm,hL⟩⟩⟩
  · exact ⟨j+2,.inr ⟨rfl,hc.2⟩,.inl ⟨hm,hL⟩⟩

theorem end_test {w : List ℕ} (hw : ∀ d∈w,d≤1) (hy : IsSquare (raised w)) :
    Region (raised w) w.length := by
  have hf : Full (raised w) w.length := inc_digits hw
  apply regions hf
  obtain ⟨z,hz⟩ := hy
  have hh := inputs hw
  change 2*raised w+1=2*Nat.ofDigits 3 w+3^w.length ∧ _ at hh
  exact ⟨z,by rw [Nat.mod_eq_of_lt (by omega : raised w<3^w.length),hz,sq]⟩

theorem infinite_local :
    ∃ Y : ℕ → ℕ, ∀ j : ℕ,
      let k := width j
      let V := Y j
      let X := original k
      Y (j+1)%3^k=V ∧ V<3^k ∧ Full V k ∧ State V k 0 ∧
      2*V+1=2*X+3^k ∧ 3^(k-1)≤X ∧ 2*X<3^k ∧
      (∃ x : ℕ, x^2 ≡ X [MOD 3^k]) ∧ (∃ y : ℕ, y^2 ≡ V [MOD 3^k]) ∧
      ¬Hit V k := by
  refine ⟨fun j => family (width j),?_⟩
  intro j
  have hk := base j
  have hs := width_step j
  unfold nextWidth at hs
  have hv := family_arithmetic hk
  have he : family (width j)%3^(width j)=family (width j) := family_mod (by omega) le_rfl
  refine ⟨family_mod (by omega) (by omega),?_,family_full (by omega),family_empty hk,
    hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2,?_⟩
  · have := Nat.mod_lt (family (width j)) (by positivity : 0<(3:ℕ)^(width j))
    rw [he] at this;exact this
  · unfold Hit
    rw [he]
    exact family_miss (by omega)

end ActiveCuts

namespace ActiveCuts
open DenseGap

def flag (Y k : ℕ) :=
  ((List.range (k+1)).filter fun a =>
    decide (2*k+4<3*a ∧ (Nat.sqrt (Y%3^a))^2=Y%3^a)).head?.getD 0

theorem computed {Y k : ℕ} : State Y k (flag Y k) := by
  let li := (List.range (k+1)).filter fun a =>
    decide (2*k+4<3*a ∧ (Nat.sqrt (Y%3^a))^2=Y%3^a)
  have eq (a : ℕ) : a∈li ↔ Live Y k a := by
    simp only [li,List.mem_filter,List.mem_range,decide_eq_true_eq,Live,Hit]
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨by omega,hb,_,hc.symm⟩
    · rintro ⟨ha,hb,z,hc⟩
      exact ⟨by omega,hb,by rw [hc,show Nat.sqrt (z^2)=z by rw [sq,Nat.sqrt_eq]]⟩
  change State Y k (li.head?.getD 0)
  cases he : li with
  | nil =>
    refine .inr ⟨rfl,fun b hb => ?_⟩
    have := (eq b).mpr hb
    simp [he] at this
  | cons b l =>
    apply Or.inl
    apply (eq b).mp
    simp [he]

theorem original_digits {k : ℕ} (hk : 6≤k) :
    ∀ i<k, original k/3^i%3≤1 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h := family_arithmetic hk
    have h' := (family_arithmetic (show 6≤k+1 by omega)).1
    rw [family_step (by omega),pow_succ] at h'
    have he : original (k+1)=original k+3^k := by omega
    intro i hi
    by_cases ha : i=k
    · subst i
      rw [he,show original k+3^k=original k+3^k*1 by ring,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega : original k<3^k)]
    have hv : 3^i*3∣3^k := by rw [←pow_succ];exact pow_dvd_pow _ (by omega)
    have hu : original (k+1)%3^k=original k := by
      rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : original k<3^k)]
    have ht := ih i (by omega)
    rw [←hu,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hv,Nat.mod_mul_right_div_self] at ht
    exact ht

theorem zero_loop (j : ℕ) :
    let k := width j
    flag (family k) k=0 ∧ flag (family (nextWidth k)) (nextWidth k)=0 ∧
    (∀ i<k, original k/3^i%3≤1) := by
  have hk := base j
  have hn : 6≤nextWidth (width j) := by unfold nextWidth;omega
  exact ⟨unique (family_full (by omega)) computed (family_empty hk),
    unique (family_full (by omega)) computed (family_empty hn),original_digits hk⟩

def Long (P : List ℕ → Prop) : Prop :=
  ∀ w : List ℕ, 10<w.length → w.getLast?=some 1 → (∀ d∈w,d≤1) →
    (∀ (p : ℕ) (v : List ℕ), p.Prime → w≠(List.replicate p v).flatten) →
    IsSquare (Nat.ofDigits 3 w) → P w → ¬IsSquare (Nat.ofDigits 3 (w.map (·+1)))

theorem reduction :
    Long (fun _ => True) ↔ Long (fun w => Region (raised w) w.length) := by
  constructor
  · exact fun h w hl ht hd hp hx _ => h w hl ht hd hp hx trivial
  · intro h w hl ht hd hp hx _ hy
    exact h w hl ht hd hp hx (end_test hd hy) hy

end ActiveCuts

#print axioms ActiveCuts.nextWidth
#print axioms ActiveCuts.Full
#print axioms ActiveCuts.Hit
#print axioms ActiveCuts.Live
#print axioms ActiveCuts.State
#print axioms ActiveCuts.transfer
#print axioms ActiveCuts.nested
#print axioms ActiveCuts.separated
#print axioms ActiveCuts.cover
#print axioms ActiveCuts.unique
#print axioms ActiveCuts.exact_test
#print axioms ActiveCuts.screen
#print axioms ActiveCuts.move
#print axioms ActiveCuts.local_hit
#print axioms ActiveCuts.local_state
#print axioms ActiveCuts.near
#print axioms ActiveCuts.live_pos
#print axioms ActiveCuts.no_three
#print axioms ActiveCuts.Allowed
#print axioms ActiveCuts.step_state
#print axioms ActiveCuts.reset
#print axioms ActiveCuts.cube
#print axioms ActiveCuts.square_unit
#print axioms ActiveCuts.family
#print axioms ActiveCuts.original
#print axioms ActiveCuts.family_step
#print axioms ActiveCuts.family_mod
#print axioms ActiveCuts.family_full
#print axioms ActiveCuts.family_miss
#print axioms ActiveCuts.family_empty
#print axioms ActiveCuts.family_arithmetic
#print axioms ActiveCuts.width
#print axioms ActiveCuts.base
#print axioms ActiveCuts.width_step
#print axioms ActiveCuts.interval_cover
#print axioms ActiveCuts.Region
#print axioms ActiveCuts.regions
#print axioms ActiveCuts.end_test
#print axioms ActiveCuts.infinite_local
#print axioms ActiveCuts.flag
#print axioms ActiveCuts.computed
#print axioms ActiveCuts.original_digits
#print axioms ActiveCuts.zero_loop
#print axioms ActiveCuts.Long
#print axioms ActiveCuts.reduction

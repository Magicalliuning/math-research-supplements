import TernaryWindow

namespace HalfRuns
/-- A block with all digits 0 or 1 and no higher digits. -/
def Row (n z : ℕ) : Prop := 2*z < 3^n ∧ MirrorDigits n z

theorem Row.last {n z : ℕ} (h : Row (n+1) z) :
    ∃ a b : ℕ, Row n a ∧ b ≤ 1 ∧ z = a+3^n*b := by
  refine ⟨z % 3^n, z / 3^n, ⟨h.2 n (by omega),?_⟩, ?_, (Nat.mod_add_div _ _).symm⟩
  · intro t ht
    rw [Nat.mod_mod_of_dvd z (pow_dvd_pow 3 ht)]
    exact h.2 t (by omega)
  · have h1 := h.1
    rw [pow_succ] at h1
    have h2 := Nat.mod_add_div z (3^n)
    by_contra! hn
    have := Nat.mul_le_mul_left (3^n) (show 2 ≤ z/3^n by omega)
    omega

theorem Row.push {n z b : ℕ} (h : Row n z) (hb : b ≤ 1) : Row (n+1) (3*z+b) := by
  refine ⟨?_,mirror_iff.mpr ?_⟩
  · rw [pow_succ]
    have := h.1
    omega
  · intro i hi
    cases i with
    | zero =>
      simp only [pow_zero,Nat.div_one,Nat.mul_add_mod_self_left]
      omega
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 3),
        Nat.div_eq_of_lt (by omega : b < 3),Nat.add_zero]
      exact mirror_iff.mp h.2 i (by omega)

theorem split_rows {h X : ℕ} (hs : X < 3^(2*h)) (hm : MirrorDigits (2*h) X) :
    ∃ a b : ℕ, Row h a ∧ Row h b ∧ X = a+3^h*b := by
  have htop : X/3^h < 3^h := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← two_mul]
    exact hs
  refine ⟨X % 3^h, X / 3^h, ⟨hm _ (by omega),?_⟩, ⟨?_,?_⟩, (Nat.mod_add_div _ _).symm⟩
  · intro t ht
    rw [Nat.mod_mod_of_dvd X (pow_dvd_pow 3 ht)]
    exact hm t (by omega)
  · have h1 := block_small (s:=h) (r:=h) hm (by omega)
    rwa [block, Nat.mod_eq_of_lt htop] at h1
  · intro t ht
    exact block_small (s:=h) (r:=t) hm (by omega)

theorem join_rows {h a b : ℕ} (ha : Row h a) (hb : Row h b) :
    Row (2*h) (a+3^h*b) := by
  have ha1 := ha.1
  have hb1 := hb.1
  refine ⟨?_,?_⟩
  · have ht := Nat.mul_le_mul_left (3^h) hb1
    rw [two_mul h,pow_add]
    nlinarith only [ha1,ht]
  · intro t ht
    by_cases ht' : t ≤ h
    · have hd : 3^t ∣ 3^h*b := dvd_mul_of_dvd_left (pow_dvd_pow 3 ht') _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero,Nat.mod_mod]
      exact ha.2 t ht'
    · let d := t-h
      have he : t = h+d := by dsimp [d]; omega
      have hd := hb.2 d (by omega)
      have hi := Nat.mul_le_mul_left (3^h) hd
      have hy : (a+3^h*b) % 3^t = a+3^h*(b % 3^d) := by
        rw [he,two_chunks,block, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : a < 3^h),
          Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega : a < 3^h), Nat.zero_add]
      rw [hy,he,pow_add]
      nlinarith only [ha1,hi]

theorem repunit_row {n z : ℕ} (he : 2*z+1 = 3^n) : Row n z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero] at he
    have hz : z=0 := by omega
    subst z
    exact ⟨by decide,by intro t _; simp⟩
  | succ n ih =>
    rw [pow_succ] at he
    have h1 : 2*(z/3)+1=3^n := by omega
    rw [show z=3*(z/3)+1 by omega]
    exact (ih h1).push le_rfl

/-- A diamond with the central closed diamond removed.
H < 3*(|u|+|v|) and |u|+|v| < H. -/
def Shell (H u v : ℤ) : Prop :=
  -H < u+v ∧ u+v < H ∧ -H < u-v ∧ u-v < H ∧
  (H < 3*(u+v) ∨ H < -3*(u+v) ∨ H < 3*(u-v) ∨ H < -3*(u-v))

theorem shell_iff {H u v : ℤ} :
    Shell H u v ↔ H < 3*(|u|+|v|) ∧ |u|+|v| < H := by
  unfold Shell
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv]; omega
  · rw [abs_of_nonneg hu,abs_of_nonpos hv]; omega
  · rw [abs_of_nonpos hu,abs_of_nonneg hv]; omega
  · rw [abs_of_nonpos hu,abs_of_nonpos hv]; omega

/-- Congruences use twice the natural moduli. Removing the factor two
would lose the upper-bound obstruction already at length 16. -/
def Phase (H X : ℤ) (t : ℕ) (u v : ℤ) : Prop :=
  u ≡ 2*X*3^t [ZMOD 2*(H+1)] ∧
  v ≡ (2*X+1-H)*3^t [ZMOD 2*(H-1)]

def Safe (h X : ℕ) : Prop :=
  ∀ t < h, ∃ u v : ℤ, Phase (3^h) X t u v ∧ Shell (3^h) u v

def jr (a b : ℕ) : ℤ := 2*(a:ℤ)-2*(b:ℤ)
def kr (h a b : ℕ) : ℤ := 2*(a:ℤ)+2*(b:ℤ)+1-3^h

theorem start_phase {h X a b : ℕ} (he : X = a+3^h*b) :
    Phase (3^h) X 0 (jr a b) (kr h a b) := by
  unfold Phase jr kr
  rw [he]
  push_cast
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨b,by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨b,by ring⟩

theorem row_shell {h a b : ℕ} (hh : 0 < h) (ha : Row h a) (hb : Row h b) :
    Shell (3^h) (jr a b) (kr h a b) := by
  have ha1 : 2*(a:ℤ) < 3^h := by exact_mod_cast ha.1
  have hb1 : 2*(b:ℤ) < 3^h := by exact_mod_cast hb.1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨c,d,hc,hd,he⟩ := ha.last
  have h2 : (a:ℤ) = c+3^n*(d:ℤ) := by exact_mod_cast he
  have h3 : 2*(c:ℤ)<3^n := by exact_mod_cast hc.1
  unfold Shell jr kr
  rw [pow_succ] at ha1 hb1 ⊢
  interval_cases d <;> norm_num at h2 <;> omega

theorem rotate_phase {n X a b d e t : ℕ}
    (hp : Phase (3^(n+1)) X t (jr (a+3^n*d) (b+3^n*e)) (kr (n+1) (a+3^n*d) (b+3^n*e))) :
    Phase (3^(n+1)) X (t+1) (jr (3*a+e) (3*b+d)) (kr (n+1) (3*a+e) (3*b+d)) := by
  have hu := hp.1.mul_right 3
  have hv := hp.2.mul_right 3
  unfold Phase
  rw [pow_succ (3:ℤ) t, ← mul_assoc _ ((3:ℤ)^t) 3, ← mul_assoc _ ((3:ℤ)^t) 3]
  constructor
  · refine Int.ModEq.trans ?_ hu
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(d:ℤ)-e,?_⟩
    unfold jr
    push_cast
    rw [pow_succ]
    ring
  · refine Int.ModEq.trans ?_ hv
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(d:ℤ)+e-1,?_⟩
    unfold kr
    push_cast
    rw [pow_succ]
    ring

theorem rotate_rows {h X : ℕ} (hh : 0 < h) (hw : Row (2*h) X) (t : ℕ) :
    ∃ a b : ℕ, Row h a ∧ Row h b ∧ Phase (3^h) X t (jr a b) (kr h a b) := by
  induction t with
  | zero =>
    obtain ⟨a,b,ha,hb,he⟩ := split_rows (by have := hw.1; omega) hw.2
    exact ⟨a,b,ha,hb,start_phase he⟩
  | succ t ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨a,b,ha,hb,hp⟩ := ih
    obtain ⟨c,d,hc,hd,rfl⟩ := ha.last
    obtain ⟨f,e,hf,he,rfl⟩ := hb.last
    exact ⟨3*c+e,3*f+d,hc.push he,hf.push hd,rotate_phase hp⟩

theorem all_shells {h X : ℕ} (hh : 0 < h) (hw : Row (2*h) X) (t : ℕ) :
    ∃ u v : ℤ, Phase (3^h) X t u v ∧ Shell (3^h) u v := by
  obtain ⟨a,b,ha,hb,hp⟩ := rotate_rows hh hw t
  exact ⟨_,_,hp,row_shell hh ha hb⟩

def Normal (H X : ℤ) (t : ℕ) (u v : ℤ) : Prop :=
  Phase H X t u v ∧ Shell H u v ∧ 1-H < v

theorem normalize {H X u v : ℤ} {t : ℕ} (hh : 1 < H)
    (hp : Phase H X t u v) (hs : Shell H u v) :
    ∃ a b : ℤ, Normal H X t a b := by
  by_cases hv : 1-H < v
  · exact ⟨_,_,hp,hs,hv⟩
  · unfold Shell at hs
    have h0 : v = 1-H := by omega
    refine ⟨u,-v,⟨hp.1,?_⟩,?_,by omega⟩
    · refine Int.ModEq.trans ?_ hp.2
      exact Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩
    · unfold Shell
      omega

theorem return_normal {h X : ℕ} {u v : ℤ} (hn : Normal (3^h) X 0 u v) :
    Normal (3^h) X h (-u) v := by
  obtain ⟨⟨hu,hv⟩,hs,hb⟩ := hn
  rw [pow_zero,mul_one] at hu hv
  refine ⟨⟨?_,?_⟩,?_,hb⟩
  · have hn' := hu.mul_right (-1)
    rw [mul_neg_one,mul_neg_one] at hn'
    refine hn'.trans (Int.modEq_iff_dvd.mpr ⟨X,?_⟩)
    ring
  · refine hv.trans (Int.modEq_iff_dvd.mpr ?_)
    obtain ⟨z,hz⟩ := three_pow_odd h
    refine ⟨(X:ℤ)-z,?_⟩
    rw [hz]
    ring
  · rw [shell_iff,abs_neg]
    exact shell_iff.mp hs

theorem small_coeff {D x a : ℤ} (hd : 0 < D) (hl : -4*D < x)
    (hu : x < 4*D) (he : x = 2*D*a) : -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show a ≤ -2 by omega) hd.le
    linarith only [hm,hl,he]
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ a by omega) hd.le
    linarith only [hm,hu,he]

theorem coeff_cases {H u v u' v' a b : ℤ} (hh : 1 < H)
    (hs : Shell H u v) (hs' : Shell H u' v') (hv : 1-H < v) (hv' : 1-H < v')
    (ha : 3*u-u' = 2*(H+1)*a) (hb : 3*v-v' = 2*(H-1)*b) :
    (a = -1 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 0 ∧ b = 1) := by
  unfold Shell at hs hs'
  obtain ⟨ha1,ha2⟩ := small_coeff (by omega) (by omega) (by omega) ha
  obtain ⟨hb1,hb2⟩ := small_coeff (by omega) (by omega) (by omega) hb
  interval_cases a <;> interval_cases b <;> norm_num at ha hb ⊢ <;> omega

theorem normal_step {H X u v u' v' : ℤ} {t : ℕ} (hh : 1 < H)
    (hn : Normal H X t u v) (hn' : Normal H X (t+1) u' v') :
    ∃ d e : ℕ, d ≤ 1 ∧ e ≤ 1 ∧
      3*u-u' = (H+1)*(2*(d:ℤ)-2*(e:ℤ)) ∧
      3*v-v' = (H-1)*(2*(d:ℤ)+2*(e:ℤ)-2) := by
  have hu : u' ≡ 3*u [ZMOD 2*(H+1)] := by
    have h1 := hn'.1.1
    rw [pow_succ,← mul_assoc] at h1
    rw [mul_comm 3 u]
    exact h1.trans (hn.1.1.mul_right 3).symm
  have hv : v' ≡ 3*v [ZMOD 2*(H-1)] := by
    have h1 := hn'.1.2
    rw [pow_succ,← mul_assoc] at h1
    rw [mul_comm 3 v]
    exact h1.trans (hn.1.2.mul_right 3).symm
  obtain ⟨a,ha⟩ := hu.dvd
  obtain ⟨b,hb⟩ := hv.dvd
  rcases coeff_cases hh hn.2.1 hn'.2.1 hn.2.2 hn'.2.2 ha hb with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨0,1,by decide,le_rfl,?_,?_⟩ <;> norm_num at ha hb ⊢ <;> linarith
  · refine ⟨1,0,le_rfl,by decide,?_,?_⟩ <;> norm_num at ha hb ⊢ <;> linarith
  · refine ⟨0,0,by decide,by decide,?_,?_⟩ <;> norm_num at ha hb ⊢ <;> linarith
  · refine ⟨1,1,le_rfl,le_rfl,?_,?_⟩ <;> norm_num at ha hb ⊢ <;> linarith

theorem mod_unique {m x y : ℤ} (he : x ≡ y [ZMOD m]) (hl : -m < y-x)
    (hu : y-x < m) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Int.le_of_dvd (by omega : 0 < y-x) he.dvd
    omega
  · exact h
  · have := Int.le_of_dvd (by omega : 0 < x-y) he.symm.dvd
    omega

theorem normal_unique {H X u v a b : ℤ} {t : ℕ}
    (h1 : Normal H X t u v) (h2 : Normal H X t a b) : u=a ∧ v=b := by
  obtain ⟨⟨hu,hv⟩,hs,hv1⟩ := h1
  obtain ⟨⟨ha,hb⟩,ht,hb1⟩ := h2
  unfold Shell at hs ht
  exact ⟨mod_unique (hu.trans ha.symm) (by omega) (by omega),
    mod_unique (hv.trans hb.symm) (by omega) (by omega)⟩

theorem track_shell {h X : ℕ} {u v : ℤ} (hH : 1 < (3:ℤ)^h)
    (hs : Safe h X) (hn : Normal (3^h) X 0 u v) (t : ℕ) (ht : t ≤ h)
    {a b : ℤ} (hn' : Normal (3^h) X t a b) :
    ∃ A B : ℕ, Row t A ∧ Row t B ∧
      3^t*u-a = (3^h+1)*jr A B ∧ 3^t*v-b = (3^h-1)*kr t A B := by
  induction t generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := normal_unique hn hn'
    have hz : Row 0 0 := repunit_row (by decide)
    exact ⟨0,0,hz,hz,by simp [jr],by simp [kr]⟩
  | succ t ih =>
    obtain ⟨c,d,hp,hc⟩ := hs t ht
    obtain ⟨e,f,hf⟩ := normalize hH hp hc
    obtain ⟨A,B,hA,hB,h1,h2⟩ := ih (by omega) hf
    obtain ⟨l,r,hl,hr,h3,h4⟩ := normal_step hH hf hn'
    refine ⟨3*A+l,3*B+r,hA.push hl,hB.push hr,?_,?_⟩
    · unfold jr at h1 ⊢
      push_cast
      rw [pow_succ (3:ℤ) t]
      linear_combination 3*h1 + h3
    · unfold kr at h2 ⊢
      push_cast
      rw [pow_succ (3:ℤ) t]
      linear_combination 3*h2 + h4

theorem reconstruct_shell {h X : ℕ} (hh : 0 < h) (hs : Safe h X) :
    ∃ A B : ℕ, Row h A ∧ Row h B ∧ Phase (3^h) X 0 (jr A B) (kr h A B) := by
  have hH : 1 < (3:ℤ)^h := one_lt_pow₀ (by decide) hh.ne'
  obtain ⟨p,q,hp,hq⟩ := hs 0 hh
  obtain ⟨u,v,hn⟩ := normalize hH hp hq
  obtain ⟨A,B,hA,hB,h1,h2⟩ := track_shell hH hs hn h le_rfl (return_normal hn)
  have he1 : u = jr A B := by
    apply mul_left_cancel₀ (show (3:ℤ)^h+1 ≠ 0 by omega)
    linear_combination h1
  have he2 : v = kr h A B := by
    apply mul_left_cancel₀ (show (3:ℤ)^h-1 ≠ 0 by omega)
    linear_combination h2
  rw [he1,he2] at hn
  exact ⟨A,B,hA,hB,hn.1⟩

theorem phase_crt {h X Z : ℕ} {u v : ℤ}
    (hx : Phase (3^h) X 0 u v) (hz : Phase (3^h) Z 0 u v) :
    (3:ℤ)^(2*h)-1 ∣ 2*((X:ℤ)-Z) := by
  have h1 := (hz.1.symm.trans hx.1).dvd
  have h2 := (hz.2.symm.trans hx.2).dvd
  rw [pow_zero,mul_one,mul_one] at h1 h2
  have ha : (3:ℤ)^h+1 ∣ (X:ℤ)-Z := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
    rw [mul_sub]
    exact h1
  have hb : (3:ℤ)^h-1 ∣ (X:ℤ)-Z := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
    rw [show (2:ℤ)*(X-Z)=(2*X+1-3^h)-(2*Z+1-3^h) by ring]
    exact h2
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨b-a,?_⟩
  rw [two_mul h,pow_add]
  linear_combination ((3:ℤ)^h+1)*hb - ((3:ℤ)^h-1)*ha

theorem mirror_safe {h X : ℕ} (hh : 0 < h) (hx : 2*X < 3^(2*h)) :
    MirrorDigits (2*h) X ↔ Safe h X := by
  constructor
  · exact fun hm t _ => all_shells hh ⟨hx,hm⟩ t
  · intro hs
    obtain ⟨a,b,ha,hb,h0⟩ := reconstruct_shell hh hs
    let Z := a+3^h*b
    have hz : Row (2*h) Z := join_rows ha hb
    have h1 := phase_crt (Z:=Z) h0 (start_phase rfl)
    have hx' : 2*(X:ℤ) < 3^(2*h) := by exact_mod_cast hx
    have hz' : 2*(Z:ℤ) < 3^(2*h) := by exact_mod_cast hz.1
    rcases lt_trichotomy X Z with hlt|heq|hgt
    · have he := Int.le_of_dvd (by omega : 0 < -(2*((X:ℤ)-Z))) (dvd_neg.mpr h1)
      have hz0 : X = 0 := by omega
      subst X
      intro t _
      simp
    · rw [heq]
      exact hz.2
    · have he := Int.le_of_dvd (by omega : 0 < 2*((X:ℤ)-Z)) h1
      have hy : 2*X+1=3^(2*h) := by exact_mod_cast (show 2*(X:ℤ)+1=3^(2*h) by omega)
      exact (repunit_row hy).2

/-- Distance to the closest multiple, for a positive modulus. -/
def near (M z : ℤ) : ℤ := min (z % M) (M-z%M)

def discrepancy (h Z t : ℕ) : ℤ :=
  near (3^h-1) (Z*3^t) - near (3^h+1) (Z*3^t)

theorem near_plus {M z : ℤ} (hm : 0 < M) :
    ∃ u : ℤ, u ≡ 2*z [ZMOD 2*M] ∧ -M ≤ u ∧ u ≤ M ∧ |u| = 2*near M z := by
  have h1 := Int.emod_nonneg z hm.ne'
  have h2 := Int.emod_lt_of_pos z hm
  have h3 := Int.emod_add_mul_ediv z M
  by_cases he : z%M ≤ M-z%M
  · refine ⟨2*(z%M),?_,by omega,by omega,?_⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨z/M,?_⟩
      linear_combination -2*h3
    · rw [near,min_eq_left he,abs_of_nonneg (by omega)]
  · refine ⟨2*(z%M-M),?_,by omega,by omega,?_⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨z/M+1,?_⟩
      linear_combination -2*h3
    · rw [near,min_eq_right (by omega),abs_of_nonpos (by omega)]
      omega

theorem near_minus {M z : ℤ} (hm : 0 < M) (t : ℕ) :
    ∃ v : ℤ, v ≡ (2*z-M)*3^t [ZMOD 2*M] ∧ -M ≤ v ∧ v ≤ M ∧
      |v| = M - 2*near M (z*3^t) := by
  let p := z*3^t
  have h1 := Int.emod_nonneg p hm.ne'
  have h2 := Int.emod_lt_of_pos p hm
  have h3 := Int.emod_add_mul_ediv p M
  refine ⟨2*(p%M)-M,?_,by omega,by omega,?_⟩
  · obtain ⟨k,hk⟩ := three_pow_odd t
    apply Int.modEq_iff_dvd.mpr
    refine ⟨p/M-k,?_⟩
    have h4 : p = z*3^t := rfl
    linear_combination -2*h3 - M*hk - 2*h4
  · change |2*(p%M)-M| = M-2*near M p
    unfold near
    rcases le_total (p%M) (M-p%M) with he|he
    · rw [min_eq_left he, abs_of_nonpos (by omega)]; omega
    · rw [min_eq_right he, abs_of_nonneg (by omega)]; omega

theorem abs_mod_unique {m a b : ℤ} (h : a ≡ b [ZMOD 2*m])
    (ha : -m ≤ a ∧ a ≤ m) (hb : -m ≤ b ∧ b ≤ m) : |a| = |b| := by
  by_cases he : -2*m < b-a ∧ b-a < 2*m
  · rw [mod_unique h (by omega) he.2]
  · have hx : a = -b := by omega
    rw [hx,abs_neg]

theorem distance_shell {h Z t : ℕ} (hh : 0 < h) :
    (∃ u v : ℤ, Phase (3^h) Z t u v ∧ Shell (3^h) u v) ↔
      0 ≤ discrepancy h Z t ∧ 3*discrepancy h Z t < 3^h := by
  have hH : 1 < (3:ℤ)^h := one_lt_pow₀ (by decide) hh.ne'
  obtain ⟨u,hu,hu1,hu2,hu3⟩ := near_plus (z:=(Z:ℤ)*3^t) (by omega : 0 < (3:ℤ)^h+1)
  obtain ⟨v,hv,hv1,hv2,hv3⟩ := near_minus (z:=(Z:ℤ)) (by omega : 0 < (3:ℤ)^h-1) t
  rw [← mul_assoc] at hu
  rw [show 2*(Z:ℤ)-(3^h-1) = 2*Z+1-3^h by ring] at hv
  have hd : |u|+|v| = 3^h-1-2*discrepancy h Z t := by
    unfold discrepancy
    omega
  have eq : (3:ℤ)^h = 3 * 3^(h-1) := by
    conv => lhs; rw [show h=h-1+1 by omega, pow_succ']
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,hs⟩
    have h0 := hs
    unfold Shell at h0
    have h1 := abs_mod_unique (ha.trans hu.symm) (by omega) ⟨hu1,hu2⟩
    have h2 := abs_mod_unique (hb.trans hv.symm) (by omega) ⟨hv1,hv2⟩
    rw [shell_iff,h1,h2] at hs
    omega
  · intro ht
    refine ⟨u,v,⟨hu,hv⟩,shell_iff.mpr ?_⟩
    omega

theorem mirror_discrepancy {h Z : ℕ} (hh : 0 < h) (hx : 2*Z < 3^(2*h)) :
    MirrorDigits (2*h) Z ↔
      ∀ t < h, 0 ≤ discrepancy h Z t ∧ 3*discrepancy h Z t < 3^h := by
  rw [mirror_safe hh hx]
  exact forall_congr' (fun _ => forall_congr' (fun _ => distance_shell hh))

/-- At odd length strip precisely the leading 1. At even length do nothing. -/
def core (h X : ℕ) : ℕ := X % 3^(2*h)

theorem window_core {h L x y : ℕ} (hl : L = 2*h ∨ L = 2*h+1) (hw : SFAWindow L x y) :
    2*core h (x^2) < 3^(2*h) ∧
    (MirrorDigits L (x^2) ↔ MirrorDigits (2*h) (core h (x^2))) := by
  have h1 := hw.2.1
  have h2 := hw.2.2
  have h3 : 2*h ≤ L := by omega
  have he : ∀ t ≤ 2*h, core h (x^2) % 3^t = x^2 % 3^t :=
    fun t ht => Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 ht)
  constructor
  · unfold core
    rcases hl with rfl|rfl
    · rw [Nat.mod_eq_of_lt (by omega : x^2 < 3^(2*h))]
      exact h1
    · rw [pow_succ (3:ℕ) (2*h)] at h1 h2
      rw [Nat.mod_eq_sub_mod (by omega : 3^(2*h) ≤ x^2),
        Nat.mod_eq_of_lt (by omega : x^2-3^(2*h) < 3^(2*h))]
      omega
  · constructor
    · intro hm t ht
      rw [he t ht]
      exact hm t (by omega)
    · intro hm t ht
      by_cases ht' : t ≤ 2*h
      · rw [← he t ht']
        exact hm t ht'
      · have hle := Nat.mod_le (x^2) (3^L)
        rw [show t=L by omega]
        omega

theorem first_iff_not_mirror {L x y : ℕ} (hw : SFAWindow L x y) :
    SFAFirst L (x^2) ↔ ¬ MirrorDigits L (x^2) := by
  refine ⟨?_,window_first hw⟩
  rintro ⟨i,_,hi,h2,_⟩ hm
  have := mirror_iff.mp hm i (by omega)
  omega

/-- A criterion in two simultaneous moduli for all actual windows. -/
theorem window_discrepancy {h L x y : ℕ} (hh : 0 < h)
    (hl : L = 2*h ∨ L = 2*h+1) (hw : SFAWindow L x y) :
    SFAFirst L (x^2) ↔ ∃ t < h,
      discrepancy h (core h (x^2)) t < 0 ∨ 3^h ≤ 3*discrepancy h (core h (x^2)) t := by
  obtain ⟨hb,hm⟩ := window_core hl hw
  rw [first_iff_not_mirror hw,hm,mirror_discrepancy hh hb]
  constructor
  · intro hn
    by_contra! ha
    exact hn ha
  · rintro ⟨t,ht,he⟩ hall
    have := hall t ht
    omega

theorem discrepancy_first {h L x y t : ℕ} (hl : L = 2*h ∨ L = 2*h+1)
    (hw : SFAWindow L x y) (ht : t < h)
    (hd : discrepancy h (core h (x^2)) t < 0 ∨
      3^h ≤ 3*discrepancy h (core h (x^2)) t) : SFAFirst L (x^2) :=
  (window_discrepancy (by omega) hl hw).mpr ⟨t,ht,hd⟩

theorem anchor_window : SFAWindow 16 4611 6541 := by
  unfold SFAWindow
  decide

theorem anchor_discrepancy : discrepancy 8 (core 8 (4611^2)) 0 = -80 := by
  unfold discrepancy near core
  decide

theorem anchor_first : SFAFirst 16 (4611^2) :=
  discrepancy_first (h:=8) (t:=0) (Or.inl rfl) anchor_window (by decide)
    (Or.inl (by rw [anchor_discrepancy]; decide))

theorem anchor_site :
    4611^2 / 3^6 % 3 = 2 ∧ MirrorDigits 6 (4611^2) ∧
    ∀ i : ℕ, i < 16 → 4611^2 / 3^i % 3 = 2 → i = 6 := by
  refine ⟨by decide,?_,?_⟩
  · intro i hi
    interval_cases i <;> decide
  · intro i hi
    interval_cases i <;> decide

theorem odd_anchor : SFAFirst 27 (1683186^2) := by
  have hw : SFAWindow 27 1683186 2577967 := by unfold SFAWindow; decide
  apply discrepancy_first (h:=13) (t:=0) (Or.inr rfl) hw (by decide)
  unfold discrepancy near core
  decide

end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Row.last
#print axioms HalfRuns.Row.push
#print axioms HalfRuns.split_rows
#print axioms HalfRuns.join_rows
#print axioms HalfRuns.repunit_row
#print axioms HalfRuns.shell_iff
#print axioms HalfRuns.start_phase
#print axioms HalfRuns.row_shell
#print axioms HalfRuns.rotate_phase
#print axioms HalfRuns.rotate_rows
#print axioms HalfRuns.all_shells
#print axioms HalfRuns.normalize
#print axioms HalfRuns.return_normal
#print axioms HalfRuns.small_coeff
#print axioms HalfRuns.coeff_cases
#print axioms HalfRuns.normal_step
#print axioms HalfRuns.mod_unique
#print axioms HalfRuns.normal_unique
#print axioms HalfRuns.track_shell
#print axioms HalfRuns.reconstruct_shell
#print axioms HalfRuns.phase_crt
#print axioms HalfRuns.mirror_safe
#print axioms HalfRuns.near_plus
#print axioms HalfRuns.near_minus
#print axioms HalfRuns.abs_mod_unique
#print axioms HalfRuns.distance_shell
#print axioms HalfRuns.mirror_discrepancy
#print axioms HalfRuns.window_core
#print axioms HalfRuns.first_iff_not_mirror
#print axioms HalfRuns.window_discrepancy
#print axioms HalfRuns.discrepancy_first
#print axioms HalfRuns.anchor_window
#print axioms HalfRuns.anchor_discrepancy
#print axioms HalfRuns.anchor_first
#print axioms HalfRuns.anchor_site
#print axioms HalfRuns.odd_anchor

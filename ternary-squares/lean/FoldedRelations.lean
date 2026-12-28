import TernaryWindow

namespace HalfRuns

/-- Split at a vanishing aligned block. Both outer remainders are centered. -/
def Gap (S R U Z : ℤ) : Prop :=
  ∃ e d : ℤ, Z = e + S*R*d ∧ -S < e ∧ e < S ∧ -U < d ∧ d < U

theorem gap_size {S R U H Z Q P ε : ℤ}
    (hS : 0 < S) (hU : 0 < U) (hH : H = S*R*U)
    (hsign : ε = -1 ∨ ε = 1)
    (hg : Gap S R U Z) (hq : 2 ≤ Q) (hp : 0 ≤ P)
    (hnd : ¬ Q ∣ P*U) (hd : (H-ε) ∣ Q*Z-P) :
    H-ε + Q ≤ Q*(S*U) + P*U ∧ R < Q+P := by
  obtain ⟨e,d,he,hes,heu,hds,hdu⟩ := hg
  let V := U*e + ε*d
  have hv : -S*U < V ∧ V < S*U := by
    have h1 := mul_le_mul_of_nonneg_left (show -S+1 ≤ e by omega) hU.le
    have h2 := mul_le_mul_of_nonneg_left (show e ≤ S-1 by omega) hU.le
    dsimp [V]
    rcases hsign with rfl | rfl <;> constructor <;> linarith only [h1,h2,hds,hdu]
  have hm : H-ε ∣ Q*V-P*U := by
    have hi : Q*V-P*U = (Q*Z-P)*U - (H-ε)*(Q*d) := by
      dsimp [V]
      rw [he,hH]
      ring
    rw [hi]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  have hn : Q*V-P*U ≠ 0 := by
    intro heq
    exact hnd ⟨V, (sub_eq_zero.mp heq).symm⟩
  have hbound : H-ε + Q ≤ Q*(S*U)+P*U := by
    have hnq : 0 ≤ Q := by omega
    have hpu := mul_nonneg hp hU.le
    rcases lt_or_gt_of_ne hn with hl|hl
    · have hi := Int.le_of_dvd (neg_pos.mpr hl) (dvd_neg.mpr hm)
      have hv1 := mul_le_mul_of_nonneg_left (show -S*U+1 ≤ V by omega) hnq
      linarith only [hi,hv1]
    · have hi := Int.le_of_dvd hl hm
      have hv1 := mul_le_mul_of_nonneg_left (show V ≤ S*U-1 by omega) hnq
      linarith only [hi,hv1,hpu]
  refine ⟨hbound,?_⟩
  have hs : 1 ≤ S := by omega
  have hε : ε ≤ 1 := by omega
  have hpu := mul_le_mul_of_nonneg_left hs (mul_nonneg hp hU.le)
  apply lt_of_mul_lt_mul_right _ (mul_pos hS hU).le
  rw [hH] at hbound
  linarith only [hbound,hpu,hq,hε]
/-- Coordinates of the low and high blocks, allowing more digits above them. -/
def low (h X : ℕ) : ℤ := ↑(X % 3^h)
def high (h X : ℕ) : ℤ := ↑(X / 3^h % 3^h)
def J2 (h X : ℕ) : ℤ := 2 * low h X - 2 * high h X
def K2 (h X : ℕ) : ℤ := 2 * low h X + 2 * high h X + 1 - 3^h

theorem chunks {h s r t : ℕ} (he : h = s+r+t) (X : ℕ) :
    low h X = ↑(X % 3^s) + (3:ℤ)^s * ↑(block X s r) +
      3^s * 3^r * ↑(block X (s+r) t) := by
  unfold low
  rw [he,two_chunks,two_chunks,pow_add]
  push_cast
  rfl

theorem high_chunks {h s r t : ℕ} (he : h = s+r+t) (X : ℕ) :
    high h X = ↑(X / 3^h % 3^s) + (3:ℤ)^s * ↑(block X (h+s) r) +
      3^s * 3^r * ↑(block X (h+(s+r)) t) := by
  change low h (X / 3^h) = _
  rw [chunks he]
  simp only [block, Nat.div_div_eq_div_mul, ← pow_add]

theorem pieces_small {h X s r t : ℕ} (he : h = s+r+t) (hm : MirrorDigits (2*h) X) :
    2 * (↑(X % 3^s) : ℤ) < 3^s ∧
    2 * (↑(X / 3^h % 3^s) : ℤ) < 3^s ∧
    2 * (↑(block X (s+r) t) : ℤ) < 3^t ∧
    2 * (↑(block X (h+(s+r)) t) : ℤ) < 3^t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast hm s (by omega)
  · exact_mod_cast block_small (s:=h) (r:=s) hm (by omega)
  · exact_mod_cast block_small (s:=s+r) (r:=t) hm (by omega)
  · exact_mod_cast block_small (s:=h+(s+r)) (r:=t) hm (by omega)

theorem same_gap {h X s r t : ℕ} (he : h = s+r+t) (hm : MirrorDigits (2*h) X)
    (hs : Same h X s r) : Gap (3^s) (3^r) (3^t) (J2 h X) := by
  obtain ⟨h1,h2,h3,h4⟩ := pieces_small he hm
  refine ⟨2 * ↑(X % 3^s) - 2 * ↑(X / 3^h % 3^s),
    2 * ↑(block X (s+r) t) - 2 * ↑(block X (h+(s+r)) t), ?_, by omega, by omega,
    by omega, by omega⟩
  unfold J2
  unfold Same at hs
  rw [chunks he, high_chunks he, hs]
  ring

theorem opp_gap {h X s r t : ℕ} (he : h = s+r+t) (hm : MirrorDigits (2*h) X)
    (hs : Opp h X s r) : Gap (3^s) (3^r) (3^t) (K2 h X) := by
  obtain ⟨h1,h2,h3,h4⟩ := pieces_small he hm
  refine ⟨2 * ↑(X % 3^s) + 2 * ↑(X / 3^h % 3^s) + 1 - 3^s,
    2 * ↑(block X (s+r) t) + 2 * ↑(block X (h+(s+r)) t) + 1 - 3^t,
    ?_, by omega, by omega, by omega, by omega⟩
  have hb : 2 * ((↑(block X s r):ℤ) + ↑(block X (h+s) r)) + 1 = 3^r := by
    unfold Opp at hs
    exact_mod_cast hs
  unfold K2
  rw [chunks he, high_chunks he, show (3:ℤ)^h = 3^s*3^r*3^t by rw [he,pow_add,pow_add]]
  linear_combination (3:ℤ)^s * hb

theorem fold_mod {h X : ℕ} (hx : X < 3^(2*h)) :
    ((3:ℤ)^h + 1 ∣ J2 h X - 2*(X:ℤ)) ∧
    ((3:ℤ)^h - 1 ∣ K2 h X - 2*(X:ℤ)) := by
  have hd : (X:ℤ) = low h X + 3^h * high h X := by
    have h := two_chunks X h h
    rw [← two_mul, Nat.mod_eq_of_lt hx] at h
    unfold high low
    unfold block at h
    exact_mod_cast h
  constructor
  · refine ⟨-2 * high h X,?_⟩
    unfold J2
    linear_combination -2 * hd
  · refine ⟨-2 * high h X - 1,?_⟩
    unfold K2
    linear_combination -2 * hd
/-- Clearing the square at the negative return. -/
theorem plus_mod {H D E w j X b : ℤ}
    (hd : j*D = w*(H-1)) (he : 2*w*E = j*(H+1)) (hx : 4*X = (E-D)^2)
    (hb : 2*w ∣ b*E) : H+1 ∣ 4*b*(j^2*X-w^2) := by
  obtain ⟨u,hu⟩ := hb
  have hsq : b*E^2 = u*j*(H+1) := by
    linear_combination E*hu + u*he
  have hlin : 4*j^2*X = (j*E-w*(H-1))^2 := by
    linear_combination j^2*hx - (j*(E-D)+(j*E-w*(H-1)))*hd
  refine ⟨j^3*u - b*j^2*(H-1) + b*w^2*(H-3),?_⟩
  linear_combination b*hlin + j^2*hsq - b*j*(H-1)*he

/-- Clearing the square at the positive return. -/
theorem minus_mod {H D E w j X c : ℤ} (ho : ∃ k : ℤ, H = 2*k+1)
    (hd : j*D = w*(H-1)) (he : 2*w*E = j*(H+1)) (hx : 4*X = (E-D)^2)
    (hc : j ∣ c*D) : H-1 ∣ 2*c*(4*w^2*X-j^2) := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨k,hk⟩ := ho
  have hsq : c*D^2 = v*w*(H-1) := by
    linear_combination D*hv + v*hd
  have hlin : 16*w^2*X = (j*(H+1)-2*w*D)^2 := by
    linear_combination 4*w^2*hx + (2*w*(E-D)+(j*(H+1)-2*w*D))*he
  refine ⟨2*w^3*v - 2*c*w^2*(H+1) + c*j^2*(k+2),?_⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination c*hlin + 4*w^2*hsq - 4*c*w*(H+1)*hd + c*j^2*(H-1)*hk

theorem plus_nd {b j w : ℕ} (t : ℕ) (hb : 0 < b) (hj : 1 < j)
    (hj3 : j.Coprime 3) (hwj : w.Coprime j) :
    ¬ 2*b*j^2 ∣ 4*b*w^2*3^t := by
  intro hd
  rw [show 4*b*w^2*3^t = 2*b*(2*w^2*3^t) by ring] at hd
  have ha := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2*b)).mp hd
  have h1 := ((hj3.pow_left 2).pow_right t).dvd_of_dvd_mul_right ha
  have h2 := ((hwj.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right h1
  have h3 := Nat.le_of_dvd (by decide : 0 < 2) h2
  nlinarith only [h3,hj]

theorem minus_nd {c j w : ℕ} (t : ℕ) (hc : 0 < c) (hw : 1 < w)
    (hw3 : w.Coprime 3) (hwj : w.Coprime j) :
    ¬ 4*c*w^2 ∣ 2*c*j^2*3^t := by
  intro hd
  rw [show 4*c*w^2 = 2*c*(2*w^2) by ring,
      show 2*c*j^2*3^t = 2*c*(j^2*3^t) by ring] at hd
  have ha := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2*c)).mp hd
  have hb : w^2 ∣ j^2 * 3^t := (dvd_mul_left _ _).trans ha
  have h1 := ((hw3.pow_left 2).pow_right t).dvd_of_dvd_mul_right hb
  have h2 := ((hwj.pow_left 2).pow_right 2).eq_one_of_dvd h1
  nlinarith only [h2,hw]

/-- D and E may be in either order. They are the actual factors, before gcd removal. -/
structure Pair (h X D E w j : ℕ) : Prop where
  hpos : 0 < h
  small : X < 3^(2*h)
  wlarge : 1 < w
  jlarge : 1 < j
  cop : w.Coprime j
  wc : w.Coprime 3
  jc : j.Coprime 3
  d : j*D + w = w*3^h
  e : 2*w*E = j*(3^h+1)
  x : E^2+D^2 = 4*X+2*D*E

theorem Pair.to_int {h X D E w j : ℕ} (hpair : Pair h X D E w j) :
    (j:ℤ)*D = w*((3:ℤ)^h-1) ∧ 2*(w:ℤ)*E = j*((3:ℤ)^h+1) ∧
    4*(X:ℤ) = ((E:ℤ)-D)^2 := by
  have hd : (j:ℤ)*D + w = w*(3:ℤ)^h := by exact_mod_cast hpair.d
  have hx : (E:ℤ)^2 + (D:ℤ)^2 = 4*(X:ℤ)+2*(D:ℤ)*E := by exact_mod_cast hpair.x
  refine ⟨?_,by exact_mod_cast hpair.e,?_⟩
  · linear_combination hd
  · linear_combination -hx

/-- Neither projection requires an order hypothesis. -/
theorem Pair.jmod {h X D E w j b : ℕ} (hp : Pair h X D E w j) (hb : 2*w ∣ b*E) :
    (3:ℤ)^h+1 ∣ ((2*b*j^2 : ℕ) : ℤ)*J2 h X - ((4*b*w^2 : ℕ) : ℤ) := by
  obtain ⟨hd,he,hx⟩ := hp.to_int
  have hh := plus_mod (b:=(b:ℤ)) hd he hx (by exact_mod_cast hb)
  have ha := (fold_mod hp.small).1
  push_cast
  apply (show ∀ a b z : ℤ, (a ∣ b) → (a ∣ z) → ∀ t u : ℤ, u = t*b+z → a ∣ u from by
    intro a b z hab haz t u hu
    rw [hu]
    exact dvd_add (dvd_mul_of_dvd_right hab t) haz) _ _ _ ha hh (2*(b:ℤ)*j^2) _
  ring

theorem Pair.kmod {h X D E w j c : ℕ} (hp : Pair h X D E w j) (hc : j ∣ c*D) :
    (3:ℤ)^h-1 ∣ ((4*c*w^2 : ℕ) : ℤ)*K2 h X - ((2*c*j^2 : ℕ) : ℤ) := by
  obtain ⟨hd,he,hx⟩ := hp.to_int
  have hh := minus_mod (c:=(c:ℤ)) (three_pow_odd h) hd he hx (by exact_mod_cast hc)
  have ha := (fold_mod hp.small).2
  push_cast
  apply (show ∀ a b z : ℤ, (a ∣ b) → (a ∣ z) → ∀ t u : ℤ, u = t*b+z → a ∣ u from by
    intro a b z hab haz t u hu
    rw [hu]
    exact dvd_add (dvd_mul_of_dvd_right hab t) haz) _ _ _ ha hh (4*(c:ℤ)*w^2) _
  ring

theorem same_bound {h X D E w j b s r : ℕ} (hp : Pair h X D E w j)
    (hb : 0 < b) (hdiv : 2*w ∣ b*E) (hs : s+r ≤ h)
    (hm : MirrorDigits (2*h) X) (hsame : Same h X s r) :
    3^r < 2*b*(j^2 + 2*w^2) := by
  let t := h-(s+r)
  have ht : h = s+r+t := by dsimp [t]; omega
  have hg := same_gap ht hm hsame
  have hnd : ¬ (((2*b*j^2 : ℕ) : ℤ) : ℤ) ∣ ((4*b*w^2 : ℕ) : ℤ)*(3:ℤ)^t := by
    exact_mod_cast plus_nd t hb hp.jlarge hp.jc hp.cop
  have hj : 2 ≤ 2*b*j^2 := by
    have h1 := Nat.mul_le_mul_left (2*b) (show 1 ≤ j^2 by have := hp.jlarge; nlinarith)
    omega
  have hmod : (3:ℤ)^h-(-1) ∣ ((2*b*j^2 : ℕ) : ℤ)*J2 h X - ((4*b*w^2 : ℕ) : ℤ) := by
    rw [sub_neg_eq_add]
    exact hp.jmod hdiv
  have hh : (3:ℤ)^h = 3^s*3^r*3^t := by rw [ht,pow_add,pow_add]
  have h := (gap_size (by positivity) (by positivity) hh (Or.inl rfl) hg
    (by exact_mod_cast hj) (by positivity) hnd hmod).2
  rw [show 2*b*(j^2+2*w^2) = 2*b*j^2+4*b*w^2 by ring]
  exact_mod_cast h

theorem opp_bound {h X D E w j c s r : ℕ} (hp : Pair h X D E w j)
    (hc : 0 < c) (hdiv : j ∣ c*D) (hs : s+r ≤ h)
    (hm : MirrorDigits (2*h) X) (hopp : Opp h X s r) :
    3^r < 2*c*(j^2 + 2*w^2) := by
  let t := h-(s+r)
  have ht : h = s+r+t := by dsimp [t]; omega
  have hg := opp_gap ht hm hopp
  have hnd : ¬ (((4*c*w^2 : ℕ) : ℤ) : ℤ) ∣ ((2*c*j^2 : ℕ) : ℤ)*(3:ℤ)^t := by
    exact_mod_cast minus_nd t hc hp.wlarge hp.wc hp.cop
  have hw : 2 ≤ 4*c*w^2 := by
    have h1 := Nat.mul_le_mul_left (4*c) (show 1 ≤ w^2 by have := hp.wlarge; nlinarith)
    omega
  have hh : (3:ℤ)^h = 3^s*3^r*3^t := by rw [ht,pow_add,pow_add]
  have h := (gap_size (by positivity) (by positivity) hh (Or.inr rfl) hg
    (by exact_mod_cast hw) (by positivity) hnd (hp.kmod hdiv)).2
  rw [show 2*c*(j^2+2*w^2) = 4*c*w^2+2*c*j^2 by ring]
  exact_mod_cast h

theorem runs_first {h x y D E w j b c s r : ℕ} (hw : SFAWindow (2*h) x y)
    (hp : Pair h (x^2) D E w j) (hs : s+r ≤ h)
    (hcase :
      (0 < b ∧ 2*w ∣ b*E ∧ Same h (x^2) s r ∧ 2*b*(j^2+2*w^2) ≤ 3^r) ∨
      (0 < c ∧ j ∣ c*D ∧ Opp h (x^2) s r ∧ 2*c*(j^2+2*w^2) ≤ 3^r)) :
    SFAFirst (2*h) (x^2) := by
  apply window_first hw
  intro hm
  rcases hcase with ⟨hb,hd,hsa,hle⟩ | ⟨hc,hd,hop,hle⟩
  · exact (same_bound hp hb hd hs hm hsa).not_ge hle
  · exact (opp_bound hp hc hd hs hm hop).not_ge hle
/-- Folded r-trit words at column s. Each is twice the usual balanced value. -/
def Jblock (h X s r : ℕ) : ℤ :=
  2 * (block X s r : ℤ) - 2 * (block X (h+s) r : ℤ)

def Kblock (h X s r : ℕ) : ℤ :=
  2 * (block X s r : ℤ) + 2 * (block X (h+s) r : ℤ) + 1 - 3^r

/-- A block of width r is moved to the top. The integer V represents the
remaining h-r trits. T stores the power of three used in this rotation. -/
def Packet (N Q P W M T m : ℤ) : Prop :=
  ∃ V : ℤ, N ∣ Q*(V + W*M) - P*T ∧
    -(m*((Q+P)*W - Q)) ≤ Q*V-P*T ∧ Q*V-P*T ≤ m*((Q+P)*W - Q)

theorem packet_of_split {S R T W H Z Q P ε M e d : ℤ}
    (hS : 1 ≤ S) (hT : 0 < T) (hW : W = S*T) (hH : H = S*R*T)
    (hsign : ε = -1 ∨ ε = 1)
    (he : -S < e ∧ e < S) (hd : -T < d ∧ d < T)
    (hsplit : Z = e + S*M + S*R*d)
    (hq : 0 ≤ Q) (hp : 0 ≤ P) (hmod : H-ε ∣ Q*Z-P) :
    Packet (H-ε) Q P W M T 1 := by
  let V := T*e + ε*d
  have hv : -W < V ∧ V < W := by
    have h1 := mul_le_mul_of_nonneg_left (show -S+1 ≤ e by omega) hT.le
    have h2 := mul_le_mul_of_nonneg_left (show e ≤ S-1 by omega) hT.le
    dsimp [V]
    rw [hW]
    rcases hsign with rfl | rfl <;> constructor <;> linarith only [h1,h2,hd.1,hd.2]
  refine ⟨V,?_,?_⟩
  · have hi : Q*(V+W*M)-P*T = (Q*Z-P)*T - (H-ε)*(Q*d) := by
      dsimp [V]
      rw [hsplit,hH,hW]
      ring
    rw [hi]
    exact dvd_sub (dvd_mul_of_dvd_left hmod _) (dvd_mul_right _ _)
  · have h1 := mul_le_mul_of_nonneg_left (show -W+1 ≤ V by omega) hq
    have h2 := mul_le_mul_of_nonneg_left (show V ≤ W-1 by omega) hq
    have h3 : T ≤ W := by rw [hW]; exact le_mul_of_one_le_left hT.le hS
    have h4 := mul_le_mul_of_nonneg_left h3 hp
    have h5 := mul_nonneg hp hT.le
    constructor <;> linarith only [h1,h2,h4,h5]

theorem Packet.add {N Q P W M T m M' T' m' : ℤ}
    (ha : Packet N Q P W M T m) (hb : Packet N Q P W M' T' m') :
    Packet N Q P W (M+M') (T+T') (m+m') := by
  obtain ⟨a,ha,hla,hua⟩ := ha
  obtain ⟨b,hb,hlb,hub⟩ := hb
  refine ⟨a+b,?_,?_⟩
  · rw [show Q*(a+b+W*(M+M'))-P*(T+T') = (Q*(a+W*M)-P*T)+(Q*(b+W*M')-P*T') by ring]
    exact dvd_add ha hb
  · constructor <;> linarith only [hla,hua,hlb,hub]

theorem Packet.sub {N Q P W M T m M' T' m' : ℤ}
    (ha : Packet N Q P W M T m) (hb : Packet N Q P W M' T' m') :
    Packet N Q P W (M-M') (T-T') (m+m') := by
  obtain ⟨a,ha,hla,hua⟩ := ha
  obtain ⟨b,hb,hlb,hub⟩ := hb
  refine ⟨a-b,?_,?_⟩
  · rw [show Q*(a-b+W*(M-M'))-P*(T-T') = (Q*(a+W*M)-P*T)-(Q*(b+W*M')-P*T') by ring]
    exact dvd_sub ha hb
  · constructor <;> linarith only [hla,hua,hlb,hub]

theorem Packet.cancel {H Q P W R ε M T m : ℤ}
    (ha : Packet (H-ε) Q P W M T m) (hh : H = W*R) (hw : 0 < W)
    (hs : ε ≤ 1) (hq : 2 ≤ Q) (hm : 1 ≤ m)
    (hr : m*(Q+P) ≤ R) (hz : M = 0) : Q ∣ P*T := by
  obtain ⟨a,hd,hl,hu⟩ := ha
  rw [hz, mul_zero, add_zero] at hd
  have hm1 := mul_le_mul_of_nonneg_right hr hw.le
  have hm2 : 2 ≤ m*Q := le_trans hq (le_mul_of_one_le_left (by omega) hm)
  have hsmall : m*((Q+P)*W-Q) < H-ε := by
    rw [hh]
    linarith only [hm1,hm2,hs]
  have he : Q*a-P*T = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd h hd
      omega
  exact ⟨a,(sub_eq_zero.mp he).symm⟩

/-- The index t counts from the upper end of a half. -/
def shift (h s r : ℕ) : ℤ := 3^(h-(s+r))

theorem j_packet {h X s r : ℕ} {Q P : ℤ}
    (hs : s+r ≤ h) (hm : MirrorDigits (2*h) X)
    (hq : 0 ≤ Q) (hp : 0 ≤ P) (hmod : (3:ℤ)^h+1 ∣ Q*J2 h X-P) :
    Packet (3^h-(-1)) Q P (3^(h-r)) (Jblock h X s r) (shift h s r) 1 := by
  let t := h-(s+r)
  have he : h = s+r+t := by dsimp [t]; omega
  obtain ⟨h1,h2,h3,h4⟩ := pieces_small he hm
  have he1 : 1 ≤ (3:ℤ)^s := by
    have : 0 < (3:ℤ)^s := by positivity
    omega
  have hw : (3:ℤ)^(h-r) = 3^s*3^t := by rw [show h-r = s+t by omega,pow_add]
  have hh : (3:ℤ)^h = 3^s*3^r*3^t := by rw [he,pow_add,pow_add]
  refine packet_of_split (T:=(3:ℤ)^t) (Z:=J2 h X)
    (e:=2 * ↑(X % 3^s) - 2 * ↑(X / 3^h % 3^s))
    (d:=2 * ↑(block X (s+r) t) - 2 * ↑(block X (h+(s+r)) t))
    he1 (by positivity) hw hh (Or.inl rfl) (by omega) (by omega) ?_ hq hp
    (by rw [sub_neg_eq_add]; exact hmod)
  unfold J2 Jblock
  rw [chunks he,high_chunks he]
  ring

theorem k_packet {h X s r : ℕ} {Q P : ℤ}
    (hs : s+r ≤ h) (hm : MirrorDigits (2*h) X)
    (hq : 0 ≤ Q) (hp : 0 ≤ P) (hmod : (3:ℤ)^h-1 ∣ Q*K2 h X-P) :
    Packet (3^h-1) Q P (3^(h-r)) (Kblock h X s r) (shift h s r) 1 := by
  let t := h-(s+r)
  have he : h = s+r+t := by dsimp [t]; omega
  obtain ⟨h1,h2,h3,h4⟩ := pieces_small he hm
  have he1 : 1 ≤ (3:ℤ)^s := by
    have : 0 < (3:ℤ)^s := by positivity
    omega
  have hw : (3:ℤ)^(h-r) = 3^s*3^t := by rw [show h-r = s+t by omega,pow_add]
  have hh : (3:ℤ)^h = 3^s*3^r*3^t := by rw [he,pow_add,pow_add]
  refine packet_of_split (T:=(3:ℤ)^t) (Z:=K2 h X)
    (e:=2 * ↑(X % 3^s) + 2 * ↑(X / 3^h % 3^s) + 1 - 3^s)
    (d:=2 * ↑(block X (s+r) t) + 2 * ↑(block X (h+(s+r)) t) + 1 - 3^t)
    he1 (by positivity) hw hh (Or.inr rfl) (by omega) (by omega) ?_ hq hp hmod
  unfold K2 Kblock
  rw [chunks he,high_chunks he,hh]
  ring

/-- A signed linear combination of r-blocks, with repetitions. M is its value,
T is the same combination of powers, and m counts terms before cancellation. -/
inductive Combo (h r : ℕ) (F : ℕ → ℤ) : ℤ → ℤ → ℤ → Prop
  | atPos (s : ℕ) (hs : s+r ≤ h) : Combo h r F (F s) (shift h s r) 1
  | plus {M T m M' T' m' : ℤ} : Combo h r F M T m → Combo h r F M' T' m' →
      Combo h r F (M+M') (T+T') (m+m')
  | minus {M T m M' T' m' : ℤ} : Combo h r F M T m → Combo h r F M' T' m' →
      Combo h r F (M-M') (T-T') (m+m')

theorem Combo.eval {h r : ℕ} {F : ℕ → ℤ} {M T m N Q P : ℤ}
    (hcomb : Combo h r F M T m)
    (hf : ∀ s, s+r ≤ h → Packet N Q P (3^(h-r)) (F s) (shift h s r) 1) :
    r ≤ h ∧ 1 ≤ m ∧ Packet N Q P (3^(h-r)) M T m := by
  induction hcomb with
  | atPos s hs => exact ⟨by omega,le_rfl,hf s hs⟩
  | plus _ _ ih ih' => exact ⟨ih.1,by linarith only [ih.2.1,ih'.2.1],ih.2.2.add ih'.2.2⟩
  | minus _ _ ih ih' => exact ⟨ih.1,by linarith only [ih.2.1,ih'.2.1],ih.2.2.sub ih'.2.2⟩

theorem Combo.lift {h r : ℕ} {F : ℕ → ℤ} {M T m ε Q P : ℤ}
    (hcomb : Combo h r F M T m) (he : ε ≤ 1)
    (hq : 2 ≤ Q) (hr : m*(Q+P) ≤ 3^r) (hz : M = 0)
    (hf : ∀ s, s+r ≤ h → Packet (3^h-ε) Q P (3^(h-r)) (F s) (shift h s r) 1) :
    Q ∣ P*T := by
  obtain ⟨hh,hm,hp⟩ := hcomb.eval hf
  exact hp.cancel (R:=3^r) (by rw [← pow_add,Nat.sub_add_cancel hh])
    (by positivity) he hq hm hr hz

abbrev Jrow (h X r s : ℕ) : ℤ := Jblock h X s r
abbrev Krow (h X r s : ℕ) : ℤ := Kblock h X s r

/-- A long signed relation in the difference row forces a square divisor. -/
theorem j_relation {h X D E w j b r : ℕ} {M T m : ℤ}
    (hp : Pair h X D E w j) (hb : 0 < b) (hd : 2*w ∣ b*E)
    (hm : MirrorDigits (2*h) X) (hcomb : Combo h r (Jrow h X r) M T m)
    (hr : m * (2*(b:ℤ)*(j^2+2*(w:ℤ)^2)) ≤ 3^r) (hz : M = 0) :
    (j:ℤ)^2 ∣ 2*T := by
  have hj : 0 < (j:ℤ)^2 := by have := hp.jlarge; positivity
  have hb' : 0 < (b:ℤ) := by exact_mod_cast hb
  have hq : 2 ≤ 2*(b:ℤ)*j^2 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (j:ℤ)^2 by omega)
      (show 0 ≤ 2*(b:ℤ) by omega)
    omega
  have hmod := hp.jmod hd
  push_cast at hmod
  have ht := hcomb.lift (Q:=2*(b:ℤ)*j^2) (P:=4*(b:ℤ)*w^2) (ε:=-1)
    (by decide) hq (by rw [show 2*(b:ℤ)*j^2+4*b*w^2 = 2*b*(j^2+2*(w:ℤ)^2) by ring]; exact hr) hz
    (fun _ hs => j_packet hs hm (by positivity) (by positivity) hmod)
  rw [show 4*(b:ℤ)*w^2*T = 2*b*((w:ℤ)^2*(2*T)) by ring] at ht
  have hc := (mul_dvd_mul_iff_left (by positivity : 2*(b:ℤ) ≠ 0)).mp ht
  have hcp := cast_coprime_cancel (t:=2*T) ((hp.cop.symm.pow_left 2).pow_right 2)
  push_cast at hcp
  exact hcp hc

/-- A long signed relation in the sum row forces the other square divisor. -/
theorem k_relation {h X D E w j c r : ℕ} {M T m : ℤ}
    (hp : Pair h X D E w j) (hc : 0 < c) (hd : j ∣ c*D)
    (hm : MirrorDigits (2*h) X) (hcomb : Combo h r (Krow h X r) M T m)
    (hr : m * (2*(c:ℤ)*(j^2+2*(w:ℤ)^2)) ≤ 3^r) (hz : M = 0) :
    (w:ℤ)^2 ∣ T := by
  have hw : 0 < (w:ℤ)^2 := by have := hp.wlarge; positivity
  have hc' : 0 < (c:ℤ) := by exact_mod_cast hc
  have hq : 2 ≤ 4*(c:ℤ)*w^2 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (w:ℤ)^2 by omega)
      (show 0 ≤ 4*(c:ℤ) by omega)
    omega
  have hmod := hp.kmod hd
  push_cast at hmod
  have ht := hcomb.lift (Q:=4*(c:ℤ)*w^2) (P:=2*(c:ℤ)*j^2) (ε:=1)
    (by decide) hq (by rw [show 4*(c:ℤ)*w^2+2*c*j^2 = 2*c*(j^2+2*(w:ℤ)^2) by ring]; exact hr) hz
    (fun _ hs => k_packet hs hm (by positivity) (by positivity) hmod)
  rw [show 4*(c:ℤ)*w^2 = 2*c*(2*(w:ℤ)^2) by ring,
      show 2*(c:ℤ)*j^2*T = 2*c*((j:ℤ)^2*T) by ring] at ht
  have hs := (mul_dvd_mul_iff_left (by positivity : 2*(c:ℤ) ≠ 0)).mp ht
  have hcp := cast_coprime_cancel (t:=T) ((hp.cop.pow_left 2).pow_right 2)
  push_cast at hcp
  exact hcp ((dvd_mul_left _ _).trans hs)

/-- Equivalently for a>0, the 2-part of a divides the 2-part of h.
The witness form keeps the statement free of valuation conventions at zero. -/
def StepOK (h a : ℕ) : Prop := ∃ n : ℕ, a ∣ h*(2*n+1)

theorem factor_power (a k : ℕ) : (3:ℤ)^a-1 ∣ 3^(a*k)-1 := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show ((3:ℤ)^a)^k*3^a-1 =
      (((3:ℤ)^a)^k-1)*3^a + (3^a-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

theorem odd_power (h n : ℕ) : (3:ℤ)^h+1 ∣ 3^(h*(2*n+1))+1 := by
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,pow_add]
    rw [show ((3:ℤ)^h)^(2*n+1)*(3^h)^2+1 =
      (((3:ℤ)^h)^(2*n+1)+1)*(3^h)^2 + (3^h+1)*(1-3^h) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

theorem step_residue {h w a : ℕ} (hw : w ∣ 3^h+1) (ha : StepOK h a) :
    ∃ z : ℤ, ((3:ℤ)^a-1 ∣ z) ∧ ((w:ℤ) ∣ z+2) := by
  obtain ⟨n,k,hk⟩ := ha
  refine ⟨(3:ℤ)^(h*(2*n+1))-1,by rw [hk]; exact factor_power a k,?_⟩
  have hd : (w:ℤ) ∣ 3^h+1 := by exact_mod_cast hw
  rw [show (3:ℤ)^(h*(2*n+1))-1+2 = 3^(h*(2*n+1))+1 by ring]
  exact hd.trans (odd_power h n)

theorem forbidden_product {h w a b : ℕ} (hw : w ∣ 3^h+1) (hw5 : 5 ≤ w)
    (ha : StepOK h a) (hb : StepOK h b) :
    ¬ (w:ℤ)^2 ∣ (3^a-1)*(3^b-1) := by
  intro hd
  obtain ⟨z,hz,hz2⟩ := step_residue hw ha
  obtain ⟨v,hv,hv2⟩ := step_residue hw hb
  have hm : (w:ℤ) ∣ z*v :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hd.trans (mul_dvd_mul hz hv))
  have h4 : (w:ℤ) ∣ 4 := by
    rw [show (4:ℤ) = z*v - (z+2)*v + 2*(v+2) by ring]
    exact dvd_add (dvd_sub hm (dvd_mul_of_dvd_left hz2 _)) (dvd_mul_of_dvd_right hv2 _)
  have := Int.le_of_dvd (by decide : (0:ℤ) < 4) h4
  omega

theorem step_odd {h a : ℕ} (ha : Odd a) : StepOK h a := by
  obtain ⟨n,rfl⟩ := ha
  exact ⟨n,dvd_mul_left _ _⟩

theorem step_divisor {h a : ℕ} (ha : a ∣ h) : StepOK h a :=
  ⟨0,by simpa using ha⟩

/-- Numerical two-sum collisions are allowed to involve carries between
balanced digits. In particular, equality in every digit is sufficient. -/
def Rectangle (F : ℕ → ℤ) (s a b : ℕ) : Prop :=
  F s + F (s+a+b) = F (s+a) + F (s+b)

theorem rectangle_combo {h r s a b : ℕ} {F : ℕ → ℤ} (hs : s+a+b+r ≤ h)
    (he : Rectangle F s a b) :
    Combo h r F 0 (3^(h-(s+a+b+r))*((3^a-1)*(3^b-1))) 4 := by
  let t := h-(s+a+b+r)
  have ht : shift h s r + shift h (s+a+b) r - (shift h (s+a) r + shift h (s+b) r) =
      3^t * ((3^a-1)*(3^b-1)) := by
    unfold shift
    rw [show h-(s+r) = t+a+b by dsimp [t]; omega,
        show h-(s+a+r) = t+b by dsimp [t]; omega,
        show h-(s+b+r) = t+a by dsimp [t]; omega,
        pow_add,pow_add,pow_add]
    dsimp [t]
    ring
  have hb := Combo.minus
    (Combo.plus (Combo.atPos (h:=h) (r:=r) (F:=F) s (by omega)) (Combo.atPos (s+a+b) hs))
    (Combo.plus (Combo.atPos (s+a) (by omega)) (Combo.atPos (s+b) (by omega)))
  rw [sub_eq_zero.mpr he,ht] at hb
  exact hb

theorem cancel_shift {w : ℕ} {T : ℤ} (hw : w.Coprime 3) (t : ℕ)
    (hd : (w:ℤ)^2 ∣ 3^t*T) : (w:ℤ)^2 ∣ T := by
  have h := cast_coprime_cancel (t:=T) ((hw.pow_left 2).pow_right t)
  push_cast at h
  exact h hd

theorem k_rectangle {h X D E w j c r s a b : ℕ} (hp : Pair h X D E w j)
    (hc : 0 < c) (hd : j ∣ c*D) (hm : MirrorDigits (2*h) X)
    (hs : s+a+b+r ≤ h) (hr : 8*c*(j^2+2*w^2) ≤ 3^r)
    (he : Rectangle (Krow h X r) s a b) :
    (w:ℤ)^2 ∣ (3^a-1)*(3^b-1) := by
  have hh : (4:ℤ)*(2*c*(j^2+2*(w:ℤ)^2)) ≤ 3^r := by
    rw [show (4:ℤ)*(2*c*(j^2+2*(w:ℤ)^2)) = 8*c*(j^2+2*(w:ℤ)^2) by ring]
    exact_mod_cast hr
  exact cancel_shift hp.wc _ (k_relation hp hc hd hm (rectangle_combo hs he) hh rfl)

theorem j_rectangle {h X D E w j b r s a d : ℕ} (hp : Pair h X D E w j)
    (hb : 0 < b) (hd : 2*w ∣ b*E) (hm : MirrorDigits (2*h) X)
    (hs : s+a+d+r ≤ h) (hr : 8*b*(j^2+2*w^2) ≤ 3^r)
    (he : Rectangle (Jrow h X r) s a d) :
    (j:ℤ)^2 ∣ 2*((3^a-1)*(3^d-1)) := by
  have hh : (4:ℤ)*(2*b*(j^2+2*(w:ℤ)^2)) ≤ 3^r := by
    rw [show (4:ℤ)*(2*b*(j^2+2*(w:ℤ)^2)) = 8*b*(j^2+2*(w:ℤ)^2) by ring]
    exact_mod_cast hr
  have hv := j_relation hp hb hd hm (rectangle_combo hs he) hh rfl
  rw [mul_left_comm (2:ℤ)] at hv
  exact cancel_shift hp.jc _ hv

theorem k_forbidden {h X D E w j c r s a b : ℕ} (hp : Pair h X D E w j)
    (hw : w ∣ 3^h+1) (hw5 : 5 ≤ w) (hc : 0 < c) (hd : j ∣ c*D)
    (hm : MirrorDigits (2*h) X) (hs : s+a+b+r ≤ h)
    (hr : 8*c*(j^2+2*w^2) ≤ 3^r) (ha : StepOK h a) (hb : StepOK h b) :
    ¬ Rectangle (Krow h X r) s a b :=
  fun he => forbidden_product hw hw5 ha hb (k_rectangle hp hc hd hm hs hr he)

theorem k_first {h x y D E w j c r s a b : ℕ} (hwnd : SFAWindow (2*h) x y)
    (hp : Pair h (x^2) D E w j) (hw : w ∣ 3^h+1) (hw5 : 5 ≤ w)
    (hc : 0 < c) (hd : j ∣ c*D) (hs : s+a+b+r ≤ h)
    (hr : 8*c*(j^2+2*w^2) ≤ 3^r) (ha : StepOK h a) (hb : StepOK h b)
    (he : Rectangle (Krow h (x^2) r) s a b) : SFAFirst (2*h) (x^2) :=
  window_first hwnd (fun hm => k_forbidden hp hw hw5 hc hd hm hs hr ha hb he)

end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.gap_size
#print axioms HalfRuns.chunks
#print axioms HalfRuns.high_chunks
#print axioms HalfRuns.pieces_small
#print axioms HalfRuns.same_gap
#print axioms HalfRuns.opp_gap
#print axioms HalfRuns.fold_mod
#print axioms HalfRuns.plus_mod
#print axioms HalfRuns.minus_mod
#print axioms HalfRuns.plus_nd
#print axioms HalfRuns.minus_nd
#print axioms HalfRuns.Pair.to_int
#print axioms HalfRuns.Pair.jmod
#print axioms HalfRuns.Pair.kmod
#print axioms HalfRuns.same_bound
#print axioms HalfRuns.opp_bound
#print axioms HalfRuns.runs_first
#print axioms HalfRuns.packet_of_split
#print axioms HalfRuns.Packet.add
#print axioms HalfRuns.Packet.sub
#print axioms HalfRuns.Packet.cancel
#print axioms HalfRuns.j_packet
#print axioms HalfRuns.k_packet
#print axioms HalfRuns.Combo.eval
#print axioms HalfRuns.Combo.lift
#print axioms HalfRuns.j_relation
#print axioms HalfRuns.k_relation
#print axioms HalfRuns.factor_power
#print axioms HalfRuns.odd_power
#print axioms HalfRuns.step_residue
#print axioms HalfRuns.forbidden_product
#print axioms HalfRuns.step_odd
#print axioms HalfRuns.step_divisor
#print axioms HalfRuns.rectangle_combo
#print axioms HalfRuns.cancel_shift
#print axioms HalfRuns.k_rectangle
#print axioms HalfRuns.j_rectangle
#print axioms HalfRuns.k_forbidden
#print axioms HalfRuns.k_first

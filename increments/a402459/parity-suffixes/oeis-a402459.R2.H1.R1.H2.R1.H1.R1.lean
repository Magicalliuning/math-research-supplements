import OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R1

-- Reduction oeis-a402459.R2.H1.R1.H2.R1.H1.R1 of step oeis-a402459.R2.H1.R1.H2.R1.H1
-- Credit: @Magicalliuning

/-!
The odd-length branch of OEIS A402459 by Himesh Neupane.
Liuning Peng with OpenAI Codex. Based on the author's valuation split,
the Hensel band estimates, and the suffix recovery argument in PR #408857.
The only import is the merged parity reduction #407195.

H1 is an arithmetic bound for this parity with independent Lean proofs in
https://github.com/Magicalliuning/math-research-supplements/tree/fe31f12e5a031ff70a11acf1d806cb8d18830642/increments/a402459
See sparse-checkpoints, valuation-frontier and hensel-band-collapse.
H2 checks only v. H3 uses d=n-2v free binary trits after the initial
nonzero digit. A modular power recovers the shifted root including its
sign, then both square values are known. H2 and H3 remain open.
-/

namespace OMA.R_oeis_a402459_R2_H1_R1_H2_R1_H1_R1

/-- Offset and near-diagonal estimates, without primitivity or root support conditions. -/
def H1 : Prop :=
  ∀ n v x y : ℕ,
    let L := 2*n+1
    10 ≤ n → 1 ≤ v → 3^v ∣ x →
    3^(L-1) ≤ x^2 → y^2 < 3^L → 2*y^2+1 = 2*x^2+3^L →
    (∀ i : ℕ, x^2/3^i%3 ≤ 1) →
    (n ≤ 2*v → 5001 ≤ n-v ∧ 29*v ≤ 225*(n-v)+995) ∧
    (2*v < n → 15 ≤ v → v ≤ 5000 → 2*v+3 ≤ n) ∧
    (2*v < n → 15 ≤ v → v ≤ 2000 → 2*v+4 ≤ n)

/-- High valuation: one possible pair of squares, with n recovered. -/
def H2 : Prop :=
  ∀ v : ℕ,
    let Q := 3^(2*v)
    let P := 3*Q
    let r := (Q+P/2)^((P+1)/2)%P
    let y := if 3*min r (P-r)<P then min r (P-r) else max r (P-r)
    let L := Nat.log 3 (2*y^2+1)
    let n := L/2
    let X := (2*y^2+1-3^L)/2
    5001 ≤ v → 10002 ≤ n → L=2*n+1 → n ≤ 2*v →
    5001 ≤ n-v → 29*v ≤ 225*(n-v)+995 →
    X%P=Q → 2*y^2+1=2*X+3^L → 3^(L-1) ≤ X → 2*X < 3^L → IsSquare X →
    ∃ i < L, X/3^i%3=2

/-- Low valuation: for fixed n,v only d trits of B are free. -/
def H3 : Prop :=
  ∀ v d B : ℕ,
    let n := 2*v+d
    let L := 2*n+1
    let P := 3^(n+1)
    let D := 3^(2*v)*(1+3*B)
    let r := (D+P/2)^((P+1)/2)%P
    let y := max r (P-r)
    let X := (2*y^2+1-3^L)/2
    1 ≤ v → 0 < d → 12 ≤ n →
    (15 ≤ v → v ≤ 5000 → 3 ≤ d) → (15 ≤ v → v ≤ 2000 → 4 ≤ d) →
    B < 3^d → (∀ i < d, B/3^i%3 ≤ 1) →
    X%P=D → 2*y^2+1=2*X+3^L → 3^(L-1) ≤ X → 2*X < 3^L → IsSquare X →
    ∃ i < L, X/3^i%3=2

theorem extract_val3 : ∀ x : ℕ, 0 < x → ∃ v u : ℕ, x = 3 ^ v * u ∧ ¬ 3 ∣ u := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases h3 : 3 ∣ x
    · obtain ⟨k, hk⟩ := h3
      have hk_pos : 0 < k := by omega
      have hk_lt : k < x := by omega
      obtain ⟨v, u, hku, hu3⟩ := ih k hk_lt hk_pos
      refine ⟨v + 1, u, ?_, hu3⟩
      rw [hk, hku, pow_succ', mul_assoc]
    · exact ⟨0, x, by simp, h3⟩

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

theorem inverse {k a B : ℕ} (ha : a%3=1) (hb : a<3^k)
    (hs : B ≡ a^2 [MOD 3^k]) :
    B^((3^k+1)/2)%3^k=a := by
  have hp : (3:ℕ)^k%2=1 := by rw [Nat.pow_mod];simp
  have ht := (cube ha k).of_dvd (pow_dvd_pow 3 (by omega : k≤k+1))
  have h1 := hs.pow ((3^k+1)/2)
  rw [←pow_mul,show 2*(((3:ℕ)^k+1)/2)=3^k+1 by omega] at h1
  have h2 := ht.mul_right a
  rw [one_mul] at h2
  rw [pow_succ] at h1
  exact (show B^((3^k+1)/2)%3^k=a%3^k from h1.trans h2).trans (Nat.mod_eq_of_lt hb)

theorem shape {k L x y : ℕ} (hb : 6≤L) (hi : L<2*k)
    (he : 2*y^2+1=2*x^2+3^L) (ht : 3^(L-1)≤x^2) (hs : y^2<3^L) :
    0<y ∧ y<3^k ∧ (3*y<3^k ∨ 3^k<2*y ∧ 3*y<2*3^k) := by
  have hz : 3≤(3:ℕ)^(L-1) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤L-1)
  have hy : 0<y := by
    by_contra! hh
    rw [show y=0 by omega] at he
    omega
  have hkk : 3≤(3:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤k)
  have hp : (3:ℕ)^(2*k)=(3^k)^2 := by rw [mul_comm 2 k,pow_mul]
  have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi.le
  rw [hp] at hh
  have hu : y<3^k := by
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    omega
  refine ⟨hy,hu,?_⟩
  rcases (by omega : L+2≤2*k ∨ L+1=2*k) with hn|hn
  · have hq := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
    rw [hp,pow_add] at hq
    left
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    nlinarith
  · have hq : (3:ℕ)^L*3=(3^k)^2 := by rw [←pow_succ,hn,hp]
    have h0 : (3:ℕ)^(L-1)*3=3^L := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤L)]
    right
    constructor
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith


theorem recover {L k x y : ℕ} (hl : 6≤L) (hk : k≤L) (hu : L<2*k)
    (ht : 3^(L-1)≤x^2) (hs : y^2<3^L) (he : 2*y^2+1=2*x^2+3^L)
    (hy : ¬3∣y) :
    let P := 3^k
    let D := x^2%P
    let r := ((D+P/2)^((P+1)/2))%P
    (if 3*min r (P-r)<P then min r (P-r) else max r (P-r))=y := by
  have h0 : 0<k := by omega
  have h3 : 3∣3^k := dvd_pow_self _ h0.ne'
  have ho (i : ℕ) : (3:ℕ)^i%2=1 := by rw [Nat.pow_mod];simp
  have hh : y^2=x^2+3^k/2+3^k*(3^(L-k)/2) := by
    have h1 := ho k
    have h2 := ho (L-k)
    have hL : (3:ℕ)^L=3^k*3^(L-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
    have hg := congrArg (fun z : ℕ => 3^k*z) (show 3^(L-k)=2*(3^(L-k)/2)+1 by omega)
    linarith only [he,hL,hg,show 3^k=2*(3^k/2)+1 by omega]
  have hm : (x^2%3^k+3^k/2) ≡ y^2 [MOD 3^k] := by
    rw [hh]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_add_mod]
  have hw := shape hl hu he ht hs
  let r := (x^2%3^k+3^k/2)^((3^k+1)/2)%3^k
  have hr : r=y ∨ r=3^k-y := by
    rcases (show y%3=1 ∨ y%3=2 by omega) with h1|h1
    · exact .inl (inverse h1 hw.2.1 hm)
    · have h2 : y^2 ≡ (3^k-y)^2 [MOD 3^k] := by
        rw [Nat.modEq_iff_dvd]
        push_cast [hw.2.1.le]
        exact ⟨(3:ℤ)^k-2*y,by ring⟩
      exact .inr (inverse (by omega) (by omega) (hm.trans h2))
  change (if 3*min r (3^k-r)<3^k then min r (3^k-r) else max r (3^k-r))=y
  split <;> omega


theorem blocks {x n v d : ℕ} (hn : n=2*v+d)
    (he : x^2%3^(2*v+1)=3^(2*v)) (hw : ∀ i : ℕ, x^2/3^i%3≤1) :
    ∃ B : ℕ, B<3^d ∧ (∀ i<d, B/3^i%3≤1) ∧
      x^2%3^(n+1)=3^(2*v)*(1+3*B) := by
  let A := x^2/3^(2*v+1)
  refine ⟨A%3^d,Nat.mod_lt _ (by positivity),?_,?_⟩
  · intro j hj
    have hh : 3^j*3∣3^d := by rw [←pow_succ];exact pow_dvd_pow _ hj
    rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hh,Nat.mod_mul_right_div_self]
    unfold A
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact hw _
  · have hz := Nat.mod_add_div (x^2%(3^(2*v+1)*3^d)) (3^(2*v+1))
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,he,←pow_add,
      show 2*v+1+d=n+1 by omega] at hz
    rw [←hz]
    change 3^(2*v)+3^(2*v+1)*(A%3^d)=_
    rw [pow_succ 3 (2*v)]
    ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402459_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n x y L T t hn hl he _ _ ht hb hs hc _ h3x _ hy9 _ _ _ _
  change 2*y^2+1=2*x^2+3^(2*n+1) at he
  change 3^(2*n+1-1)≤x^2 at ht
  change y^2<3^(2*n+1) at hs
  change 2*x^2+1≤3^(2*n+1) at hb
  have hx : 0<x := by
    have : 0<3^(2*n+1-1) := by positivity
    by_contra! h
    rw [show x=0 by omega] at ht
    omega
  obtain ⟨v,u,hxu,hu⟩ := extract_val3 x hx
  have hv : 1≤v := by
    by_contra! h
    rw [show v=0 by omega,pow_zero,one_mul] at hxu
    exact hu (hxu ▸ h3x)
  have hy : ¬3∣y := by
    intro h
    have := pow_dvd_pow_of_dvd h 2
    omega
  have hdv : 3^v∣x := ⟨u,hxu⟩
  have hp : 2*v<2*n+1 := by
    have hh := Nat.pow_le_pow_left (Nat.le_of_dvd hx hdv) 2
    rw [←pow_mul,mul_comm v 2] at hh
    by_contra! heq
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) heq
    omega
  have hd : x^2%3^(2*v+1)=3^(2*v) := by
    have hs' : u^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (by omega : u%3=1 ∨ u%3=2) with h|h <;> rw [h]
    rw [hxu,mul_pow,←pow_mul,mul_comm v 2,pow_succ 3 (2*v),Nat.mul_mod_mul_left,hs',mul_one]
  have hx' : (2*y^2+1-3^(2*n+1))/2=x^2 := by
    rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  obtain ⟨hh,hb2,hb3⟩ := h1 n v x y (by omega) hv hdv ht hs he hc
  by_cases h : n≤2*v
  · obtain ⟨hm,hb'⟩ := hh h
    have hr := recover (by omega) hp (by omega) ht hs he hy
    dsimp only at hr
    rw [hd,pow_succ' 3 (2*v)] at hr
    have hlog : Nat.log 3 (2*y^2+1)=2*n+1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ 3 (2*n+1)];omega)
    specialize h2 v
    dsimp only at h2
    rw [hr,hlog,show (2*n+1)/2=n by omega,hx',←pow_succ' 3 (2*v)] at h2
    obtain ⟨j,_,hj⟩ := h2 (by omega) (by omega) rfl h hm hb' hd he ht (by omega) ⟨x,sq x⟩
    have := hc j
    omega
  · let d := n-2*v
    have hnd : n=2*v+d := by unfold d;omega
    obtain ⟨B,hB,hBc,hD⟩ := blocks hnd hd hc
    have hr := recover (by omega) (by omega : n+1≤2*n+1) (by omega) ht hs he hy
    dsimp only at hr
    rw [hD] at hr
    let P := (3:ℕ)^(n+1)
    let r := (3^(2*v)*(1+3*B)+P/2)^((P+1)/2)%P
    have hsize : P<2*y := by
      have h0 := shape (by omega) (by omega : 2*n+1<2*(n+1)) he ht hs
      have hv' : 3^n≤x := by
        rw [Nat.add_sub_cancel,mul_comm 2 n,pow_mul] at ht
        by_contra! hv'
        have := Nat.pow_lt_pow_left hv' (by decide : 2≠0)
        omega
      have hh' : x<y := by nlinarith
      unfold P
      rw [pow_succ]
      rw [pow_succ] at h0
      omega
    change (if 3*min r (P-r)<P then min r (P-r) else max r (P-r))=y at hr
    have hsel : max r (P-r)=y := by split at hr <;> omega
    specialize h3 v d B
    dsimp only at h3
    rw [←hnd] at h3
    unfold r P at hsel
    rw [hsel,hx'] at h3
    obtain ⟨j,_,hj⟩ := h3 hv (by omega) hn
      (fun ha hu => by have := hb2 (by omega) ha hu;omega)
      (fun ha hu => by have := hb3 (by omega) ha hu;omega)
      hB hBc hD he ht (by omega) ⟨x,sq x⟩
    have := hc j
    omega

end OMA.R_oeis_a402459_R2_H1_R1_H2_R1_H1_R1

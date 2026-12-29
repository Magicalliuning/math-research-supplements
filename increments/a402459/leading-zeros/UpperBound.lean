import Iterate

namespace PrefixSquare

theorem precise {T u j D P : ℕ} (ht : 0<T) (he : Approx T u j D P)
    (hj : u^(j+2) ≤ T^(j+1)) : D*u ≤ P+2*D := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<T^(j+1) by positivity)
  linarith only [he.close,Nat.mul_le_mul_left D hj]

theorem round {n s P B w u : ℕ} (hl : P≤3^s*B*u) (hu : 3^s*B*u ≤ P+2*(3^s*B))
    (hw : ds (s+n) P ≤ w) : ds n (B*u) ≤ w+2*B := by
  let T := 3^s
  have hp : 0<T := by unfold T; positivity
  have hq : P/T ≤ B*u := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (Nat.mul_div_le P T).trans (by rw [← mul_assoc]; exact hl)
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hq
  have h2 : e≤2*B := by
    have hr := Nat.mod_add_div P T
    have ht := Nat.mod_lt P hp
    by_contra! h
    have hh := Nat.mul_le_mul_left T h
    rw [Nat.mul_succ] at hh
    change T*B*u ≤ P+2*(T*B) at hu
    rw [mul_assoc T B u,he] at hu
    linarith only [hu,hr,ht,hh]
  rw [split] at hw
  rw [he]
  apply (add n _ _).trans
  exact Nat.add_le_add (by unfold T; omega) ((small n e).trans h2)

/-- A polynomial in the weight parameter w for each fixed j. -/
def limit (j w : ℕ) := cap (exponent j) (budget j w + 2*2^(exponent j+1))

theorem frame_limit {n u A j w : ℕ} (hf : Frame (3^n) A u)
    (hd : Dense n (u^2)) (hj : u^(j+2) ≤ (3^n)^(j+1))
    (hw : ds n A ≤ w) (ha : A < 3^n) : n ≤ limit j w := by
  obtain ⟨s,P,hc,hp⟩ := approximate hf (fun i => (trim ha i).trans hw) ⟨n,rfl⟩ j
  have hh := precise hf.pos hc hj
  exact scaled hd (exponent j) _ (round hc.below hh (hp (s+n)))

theorem complement_frame {T A B y u : ℕ} (ht : 1<T) (hy : u+y=T)
    (hs : T^2 ≤ 2*y^2+1) (hb : B<T) (he : y^2+1+B+T*A=T^2) :
    Frame T A u ∧ u≤A+1 := by
  have hl : 2*u≤T := by
    by_contra! hh
    have : 2*y+1≤T := by omega
    have h0 : 0 < y := by
      by_contra! h
      nlinarith
    nlinarith [Nat.pow_le_pow_left this 2]
  have h1 : A*T+u^2+1+B=2*T*u := by rw [←hy] at he ⊢; linarith
  refine ⟨⟨by omega,hl,by omega,by linarith⟩,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<T)
  linarith only [h1,hb,Nat.mul_le_mul_right u (show u≤T by omega)]

theorem high_weight {n A B y j w : ℕ} (hn : 0<n)
    (he : y^2+1+B+3^n*A=(3^n)^2) (hs : (3^n)^2 ≤ 2*y^2+1)
    (hb : B<3^n) (ha : A < 3^n) (hd : Dense n (y^2))
    (hj : (A+1)^(j+2) ≤ (3^n)^(j+1)) (hw : ds n A ≤ w) :
    n ≤ limit j w := by
  have ht : 1 < (3:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
  have hy : y≤3^n := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hy
  have hy' : u+y=3^n := by omega
  obtain ⟨hf,hle⟩ := complement_frame ht hy' hs hb he
  have hm : u^2 ≡ y^2 [MOD 3^n] := by
    have hh : u^2 + 3^n*(2*y) = y^2 + 3^n*3^n := by rw [←hy'];ring
    exact (Nat.modEq_iff_dvd).mpr ⟨(2:ℤ)*y-3^n,by
      have hz : (u:ℤ)^2 + 3^n*(2*(y:ℤ)) = (y:ℤ)^2 + 3^n*3^n := by exact_mod_cast hh
      push_cast
      linarith⟩
  exact frame_limit hf (dense_of_mod hd hm.symm)
    ((Nat.pow_le_pow_left hle _).trans hj) hw ha

end PrefixSquare

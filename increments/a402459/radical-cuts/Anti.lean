import Match

namespace RadicalCut

theorem cut_eq (X s r : ℕ) :
    X=3^(s+r)*(X/3^(s+r))+3^s*block X s r + X%3^s := by
  have ht := Nat.mod_add_div (X%(3^s*3^r)) (3^s)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←pow_add] at ht
  unfold block
  have := Nat.mod_add_div X (3^(s+r))
  omega

theorem complement {z i d r : ℕ}
    (h1 : 2*(z^2%3^i) < 3^i) (h2 : 2*(z^2%3^(i+d)) < 3^(i+d))
    (he : 2*(block (z^2) i r+block (z^2) (i+d) r)+1=3^r) :
    ∃ A B, 0<A ∧ 0<B ∧ B≤3^(i+d) ∧ Signed A B (i+d+r) (2*(3^d+1)) z := by
  let X := z^2
  let A := 2*(X/3^(i+r)+X/3^(i+d+r))+1
  let S := 3^(i+d)
  let q := 2*(3^d+1)
  let b := 2*(3^d*(X%3^i)+X%S)
  have h : q*X+S=3^(i+d+r)*A+b := by
    have hf := cut_eq X i r
    have hg := cut_eq X (i+d) r
    have he' : 2*(block X i r+block X (i+d) r)+1=3^r := he
    unfold q A b S
    rw [pow_add 3 (i+d) r,pow_add 3 i d] at hg ⊢
    rw [pow_add 3 i r] at hf ⊢
    linarith only [congrArg (fun v => 2*3^d*v) hf,congrArg (fun v => 2*v) hg,
      congrArg (fun v => 3^i*3^d*v) he']
  have h0 : b≤2*S := by
    have hl : 2*3^d*(X%3^i) ≤ S := by
      unfold S X; rw [pow_add]
      linarith only [Nat.mul_le_mul_left (3^d) h1.le]
    unfold b
    change 2*(X%S)<S at h2
    linarith only [hl,h2]
  have ho : b≠S := by
    have hf : S%2=1 := by unfold S; rw [Nat.pow_mod];simp
    unfold b
    omega
  have ha : 0<A := by unfold A;omega
  rcases lt_or_gt_of_ne ho with hlt|hlt
  · exact ⟨A,S-b,ha,by omega,by omega,.inr (by change q*X+(S-b)=_;omega)⟩
  · exact ⟨A,b-S,ha,by omega,by omega,.inl (by change _=q*X;omega)⟩

theorem zero_run {z s r : ℕ} (he : block (z^2) s r=0)
    (ht : 3^(s+r) ≤ z^2) (hn : ¬3^(s+r)∣z^2) :
    ∃ A B, 0<A ∧ 0<B ∧ B≤3^s ∧ Signed A B (s+r) 1 z := by
  have h := cut_eq (z^2) s r
  rw [he,mul_zero,add_zero] at h
  have hp : 0 < z^2/3^(s+r) := Nat.div_pos ht (by positivity)
  have hv : 0<z^2%3^s := by
    by_contra! h0
    exact hn ⟨_,by rw [show z^2%3^s=0 by omega,add_zero] at h;exact h⟩
  exact ⟨_,_,hp,hv,(Nat.mod_lt _ (by positivity)).le,.inl (by rw [one_mul];exact h.symm)⟩

theorem one_run {z s r : ℕ} (he : 2*block (z^2) s r+1=3^r)
    (hs : 2*(z^2%3^s)<3^s) :
    ∃ A B, 0<A ∧ 0<B ∧ B≤3^s ∧ Signed A B (s+r) 2 z := by
  have h := cut_eq (z^2) s r
  refine ⟨2*(z^2/3^(s+r))+1,3^s-2*(z^2%3^s),by omega,by omega,by omega,.inr ?_⟩
  have hh := Nat.sub_add_cancel hs.le
  rw [pow_add] at h ⊢
  linarith only [h,hh,congrArg (fun v => 3^s*v) he]

end RadicalCut

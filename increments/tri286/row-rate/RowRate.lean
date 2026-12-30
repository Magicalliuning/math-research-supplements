import SignedGuard

/-!
# Row parity growth forced by a missing column

Liuning Peng with OpenAI Codex (GPT-6), Apache-2.0.
This builds on the transport estimate from the merged R1.H2.R2
parent. Applying weights of the *same* sign on both orientations
controls a difference of counts, complementing the parent's sum
estimate. All three projections are taken at the fixed cut zero.
-/
namespace Tri286.RowRate
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2
open OMA.R_oeis_a286297_R1_H2_R2.Diag Tri286.ParityCounts
open OMA.R_oeis_a286297_R1_H2_R2_H1_R2
open scoped Classical

private def cone (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (f i:ℤ)*((n-i:ℕ):ℤ)

private def src (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if x+J < r x+C then 1 else 0
private noncomputable def mid (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0
private noncomputable def far (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0

private def comp (f : ℕ → ℕ) (i : ℕ) := 1-f i

private def aux (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (-1:ℤ)^i*(f i:ℤ)

private lemma phase (i : ℕ) : (-1:ℤ)^i = 1 ∨ (-1:ℤ)^i = -1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ];omega

private lemma every_second (i j : ℕ) (e : i%2=j%2) :
    (-1:ℤ)^i=(-1:ℤ)^j := by
  conv_lhs => rw [← Nat.mod_add_div i 2,pow_add,pow_mul]
  conv_rhs => rw [← Nat.mod_add_div j 2,pow_add,pow_mul]
  norm_num [e]

private lemma total (a d : ℕ) :
    aux (fun _ => 1) (a+2*d)=aux (fun _ => 1) a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a+2*(d+1)=a+2*d+1+1 by omega]
    unfold aux at *
    rw [sum_range_succ,sum_range_succ,ih,pow_succ]
    ring

private lemma diff (r : ℕ → ℕ) (n : ℕ) :
    crossing r n=aux (src r 0 0) n-aux (far r 0 0) n := by
  unfold crossing aux
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e : (∃ j, j < r j ∧ 2*r j=i+j) ↔ (∃ j < i, j < r j ∧ 2*r j=i+j) := by
    constructor
    · rintro ⟨j,h,b⟩; exact ⟨j,by omega,h,b⟩
    rintro ⟨j,_,h,b⟩;exact ⟨j,h,b⟩
  simp only [src,far,add_zero,mul_zero,e,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sub]

private lemma complement (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n : ℕ) :
    aux (comp f) n=aux (fun _ => 1) n-aux f n := by
  unfold aux
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [comp,Nat.cast_sub (hf i),mul_sub]

private lemma expand_cost (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (x D : ℕ → ℕ) (ix : Function.Injective x) (iD : Set.InjOn D {i | g i=1})
    (rel : ∀ i, g i=1 → f (x i)=1 ∧ x i+2*D i=i)
    (a d h : ℕ) (k : ℤ) (hk : |k| ≤ h) :
    cone g (a+2*d)-k*aux g (a+2*d) ≤
      cone f a-k*aux f a + (d:ℤ)*d+d + (h:ℤ)*h+h := by
  let w (i : ℕ) := -k*(-1:ℤ)^i
  have b := transport f g hf hg x D ix iD rel a d h w (by
    intro i
    dsimp only [w]
    simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,mul_one] using hk) (by
    intro i hi
    dsimp only [w]
    rw [every_second i (x i) (by have := (rel i hi).2;omega)])
  have e (p : ℕ → ℕ) (n : ℕ) :
      (∑ i ∈ range n, (p i:ℤ)*w i) = -(k*aux p n) := by
    rw [aux,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [w]
    ring
  change cone g (a+2*d)+(∑ i ∈ range (a+2*d), (g i:ℤ)*w i) ≤
      cone f a+(∑ i ∈ range a, (f i:ℤ)*w i)+(d:ℤ)*d+d+(h:ℤ)*h+h at b
  rw [e,e] at b
  exact b

variable {v : ℕ} {r : ℕ → ℕ}

private noncomputable def gap (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  2*(cone (src r 0 0) n-cone (far r 0 0) n)

private lemma orientations (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c d h : ℕ) (z : ℤ) (hz : |z| ≤ h) :
    let n := c+2*d
    (cone (far r 0 0) n-z*aux (far r 0 0) n ≤
       cone (src r 0 0) c-z*aux (src r 0 0) c+(d:ℤ)*d+d+(h:ℤ)*h+h) ∧
    ((n:ℤ)*n+n-((c:ℤ)*c+c)+2*z*(crossing r n+crossing r c) ≤
       gap r n+gap r c+4*((d:ℤ)*d+d+(h:ℤ)*h+h)) := by
  intro n
  let y (i : ℕ) := 2*r i-i
  have rel (i : ℕ) : y i+i=2*r i := by have := (hr i).1;dsimp [y];omega
  have yi : Function.Injective y := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have far_y (i : ℕ) : far r 0 0 (y i)=src r 0 0 i := by
    simp only [far,src,add_zero,mul_zero]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j,hj,h⟩
      have := rel j
      have eq := yi (show y j=y i by omega)
      exact eq ▸ hj
    exact fun hi => ⟨i,hi,(rel i).symm⟩
  choose x hx using opposite_rows r hr
  change ∀ i, y (x i)=i at hx
  have xi : Function.Injective x := Function.LeftInverse.injective hx
  let L (i : ℕ) := r (x i) - x i
  let R (i : ℕ) := i-r i
  have left (i : ℕ) (hi : far r 0 0 i=1) : src r 0 0 (x i)=1 ∧ x i+2*L i=i := by
    have b := far_y (x i)
    rw [hx i,hi] at b
    refine ⟨b.symm,?_⟩
    have u := rel (x i)
    rw [hx i] at u
    dsimp [L]
    simp only [src,add_zero] at b
    split at b <;> omega
  have li : Set.InjOn L {i | far r 0 0 i=1} := by
    intro i hi j hj he
    have e₁ := (left i hi).2
    have e₂ := (left j hj).2
    have h₁ := rel (x i)
    have h₂ := rel (x j)
    rw [hx i] at h₁
    rw [hx j] at h₂
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  have right (i : ℕ) (hi : comp (src r 0 0) i=1) :
      comp (far r 0 0) (y i)=1 ∧ y i+2*R i=i := by
    refine ⟨by rwa [comp,far_y],?_⟩
    have := rel i
    dsimp [R]
    simp only [comp,src,add_zero] at hi
    split at hi <;> omega
  have ri : Set.InjOn R {i | comp (src r 0 0) i=1} := by
    intro i hi j hj he
    have := (right i hi).2
    have := (right j hj).2
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inl (by omega))

  have b := expand_cost (src r 0 0) (far r 0 0) (src_le r 0 0) (far_le r 0 0)
    x L xi li left c d h z hz
  have k := expand_cost (comp (far r 0 0)) (comp (src r 0 0))
    (by intro i;unfold comp;omega) (by intro i;unfold comp;omega) y R yi ri right c d h z hz
  refine ⟨b,?_⟩
  rw [complement (src r 0 0) (src_le r 0 0),complement (far r 0 0) (far_le r 0 0),total] at k
  rw [diff,diff]
  have norm (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (t : ℕ) :
      2*cone (comp f) t=(t:ℤ)*t+t-2*cone f t := comp_cone f hf t
  unfold gap
  dsimp only [n]
  linarith only [b,k,norm (src r 0 0) (src_le r 0 0) (c+2*d),norm (far r 0 0) (far_le r 0 0) c]

private noncomputable def excess (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  2*(cone (src r 0 0) n:ℝ) - Real.sqrt 2/2 * (n:ℝ)^2

private noncomputable def balance (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  (gap r n:ℝ) - (Real.sqrt 2-1)*(n:ℝ)^2

private def major (r : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ n : ℕ, gap r n ≤ 2*cone (mid r 0 0) n + 2*(K:ℤ)*n

private lemma major_missing (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ K, major r K := by
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact mc (occurs_at_Y r hr _ i (by omega))
  obtain ⟨K,h⟩ := upper_missing r hr _ _ miss
  refine ⟨K,fun n => ?_⟩
  have b := h n
  rw [cone_identity hr] at b
  change cone (src r 0 0) n-cone (mid r 0 0) n-cone (far r 0 0) n ≤ (K:ℤ)*n at b
  unfold gap
  linarith

private lemma split (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    {K : ℕ} (up : major r K) (n : ℕ) (hn : 0 < n) :
    ∃ c d : ℕ, n=c+2*d ∧ 0 ≤ (c:ℝ)-Real.sqrt 2*d ∧ (c:ℝ)-Real.sqrt 2*d ≤ 4 ∧
      d ≤ c ∧ c ≤ 2*d+4 ∧
      balance r n ≤ excess r (2*d)+(16+2*(K:ℝ))*n ∧
      excess r n ≤ balance r n+excess r c+18*n := by
  obtain ⟨c,d,e,lo,hi,hd,hc⟩ := rounding_Y n
  refine ⟨c,d,e,lo,hi,hd,hc,?_⟩
  have a : (gap r n:ℝ) ≤ 2*(cone (mid r 0 0) n:ℝ) + 2*(K:ℝ)*n := by exact_mod_cast up n
  have b : 2*(cone (mid r 0 0) n:ℝ) ≤ 2*(cone (src r 0 0) (2*d):ℝ)+(c:ℝ)*c := by
    rw [show n=2*d+c by omega]
    exact_mod_cast middle_bound hr (2*d) c
  have hl : (cone (far r 0 0) n:ℝ) ≤ (cone (src r 0 0) c:ℝ)+(d:ℝ)*d+d := by
    have g := (orientations hr c d 0 0 (by norm_num)).1
    simp only [zero_mul,sub_zero,Nat.cast_zero,add_zero] at g
    rw [e]
    exact_mod_cast g
  have q := sqrt_split c d lo hi
  have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
  rw [en] at q
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have dn : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  unfold balance excess
  constructor
  · push_cast
    linarith only [a,b,q.1,n1]
  unfold gap
  push_cast
  linarith only [hl,q.2,n1,dn]

private lemma small (r : ℕ → ℕ) (n : ℕ) (hn : n ≤ 16) :
    excess r n ≤ 17*(n:ℝ) := by
  have p : cone (src r 0 0) n ≤ cone (fun _ => 1) n := by
    apply sum_le_sum
    intro i _
    have b : src r 0 0 i ≤ 1 := src_le r 0 0 i
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)
  have q : 2*cone (fun _ => 1) n = (n:ℤ)*n+n := full_cone n
  have e : 2*(cone (src r 0 0) n:ℝ) ≤ (n:ℝ)*n+n := by
    exact_mod_cast (show 2*cone (src r 0 0) n ≤ (n:ℤ)*n+n by omega)
  have l : (n:ℝ) ≤ 16 := by exact_mod_cast hn
  unfold excess
  linarith only [e,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) n),
    show 0 ≤ Real.sqrt 2/2*(n:ℝ)^2 by positivity]

private lemma logarithmic (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    {K : ℕ} (up : major r K) (k n : ℕ) (scale : 2^k*n ≤ 3^k*16) :
    excess r n ≤ (34+2*(K:ℝ))*(k+1)*n := by
  induction k generalizing n with
  | zero =>
    have b := small r n (by simpa using scale)
    push_cast
    linarith [show 0 ≤ (K:ℝ)*n by positivity,Nat.cast_nonneg (α:=ℝ) n]
  | succ k ih =>
    by_cases z : n ≤ 16
    · push_cast
      nlinarith [small r n z,show 0 ≤ (k:ℝ)*K*n by positivity,show 0 ≤ (k:ℝ)*n by positivity,
        show 0 ≤ (K:ℝ)*n by positivity]
    obtain ⟨c,d,e,_,_,hd,hc,b,f⟩ := split hr up n (by omega)
    have step (m : ℕ) (hm : 3*m ≤ 2*n) : 2^k*m ≤ 3^k*16 := by
      rw [pow_succ,pow_succ] at scale
      have a := Nat.mul_le_mul_left (2^k) hm
      linarith only [a,scale]
    have b₁ := ih c (step c (by omega))
    have b₂ := ih (2*d) (step (2*d) (by omega))
    have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
    have t := congrArg (fun x : ℝ => (34+2*(K:ℝ))*(k+1)*x) en
    push_cast at b₁ b₂ t ⊢
    linarith only [b,f,b₁,b₂,t]

private lemma dyadic {k n : ℕ} (e : n ≤ 2^k) :
    2^(2*k)*n ≤ 3^(2*k)*16 := by
  rw [pow_mul,pow_mul]
  have h := Nat.mul_le_mul_left ((2^2)^k) e
  rw [← mul_pow] at h
  exact h.trans ((Nat.pow_le_pow_left (by decide : (2:ℕ)^2*2 ≤ 3^2) k).trans
    (Nat.le_mul_of_pos_right _ (by decide)))

private lemma envelope (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    {K : ℕ} (up : major r K) (k n : ℕ) (e : n ≤ 2^k) :
    balance r n ≤ (100+6*(K:ℝ))*(k+1)*n := by
  by_cases hn : n=0
  · simp [hn,balance,gap,cone]
  obtain ⟨c,d,eq,_,_,_,_,b,_⟩ := split hr up n (by omega)
  have q := logarithmic hr up (2*k) (2*d) (dyadic (show 2*d ≤ 2^k by omega))
  have l : 2*(d:ℝ) ≤ n := by exact_mod_cast (show 2*d ≤ n by omega)
  have h := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (34+2*(K:ℝ))*(2*k+1) by positivity)
  push_cast at q b
  linarith only [b,q,h,show (0:ℝ) ≤ K*n by positivity,show (0:ℝ) ≤ K*k*n by positivity,
    show (0:ℝ) ≤ k*n by positivity,Nat.cast_nonneg (α:=ℝ) n]

private lemma initial (r : ℕ → ℕ) (n : ℕ) : |crossing r n| ≤ (n:ℤ) := by
  unfold crossing
  apply le_trans (abs_sum_le_sum_abs _ _)
  have t : (∑ _i ∈ range n, (1:ℤ))=(n:ℤ) := by simp
  apply le_trans _ t.le
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  split_ifs <;> norm_num

private lemma decay_step (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (N : ℕ) (A : ℝ) (ha : 0 ≤ A) (ub : ∀ i ≤ N, balance r i ≤ A*i)
    (n : ℕ) (hn : 8 ≤ n) (le : n ≤ N) :
    ∃ c : ℕ, 4*c ≤ 3*n ∧ ((crossing r n:ℝ)+crossing r c)^2 ≤ (32*A+400)*n := by
  obtain ⟨c,d,e,lo,hi,_,hc⟩ := rounding_Y n
  have round := square_round c d lo hi
  have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
  rw [en] at round
  have h₂ : (c:ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  have h₃ : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have x := ub n le
  have y := ub c (by omega)
  unfold balance at x y
  have h₅ : (((crossing r n+crossing r c:ℤ):ℝ))^2 ≤ 16*(16+(2*A+4)*n)+50 := by
    apply optimize
    intro k h hk
    have b := (orientations hr c d h k hk).2
    rw [← e] at b
    have u : (n:ℝ)*n+n-((c:ℝ)*c+c)+2*(k:ℝ)*(crossing r n+crossing r c:ℝ) ≤
        (gap r n:ℝ)+gap r c+4*((d:ℝ)*d+d+(h:ℝ)*h+h) := by exact_mod_cast b
    push_cast
    linarith only [x,y,round,h₂,h₃,mul_le_mul_of_nonneg_left h₂ ha,u]
  refine ⟨c,by omega,?_⟩
  push_cast at h₅
  have n₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [h₅,n₀]

private lemma decay (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (N : ℕ) (A : ℝ) (ha : 0 ≤ A) (ub : ∀ i ≤ N, balance r i ≤ A*i) :
    (crossing r N:ℝ)^2 ≤ 64*(32*A+400)*N := by
  let B := 64*(32*A+400)
  suffices ∀ n ≤ N, (crossing r n:ℝ)^2 ≤ B*n from this N le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro le
    by_cases hn : n < 8
    · have p : |(crossing r n:ℝ)| ≤ n := by exact_mod_cast initial r n
      have q := pow_le_pow_left₀ (abs_nonneg _) p 2
      rw [sq_abs] at q
      have l : (n:ℝ) ≤ 8 := by exact_mod_cast hn.le
      dsimp only [B]
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n)]
    obtain ⟨c,hc,b⟩ := decay_step hr N A ha ub n (by omega) le
    have p : 4*(c:ℝ) ≤ 3*n := by exact_mod_cast hc
    have u := mul_le_mul_of_nonneg_left p (show 0 ≤ B by dsimp only [B];positivity)
    have v := ih c (by omega) (by omega)
    dsimp only [B] at u v ⊢
    linarith only [u,v,b,sq_nonneg (8*(crossing r n:ℝ)+9*crossing r c),
      mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

private lemma shift_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (rows r n:ℝ)^2 ≤ 2*(crossing r n:ℝ)^2 + D*n := by
  let b := 3*(v:ℤ)+9*c.natAbs+6*c.toNat
  refine ⟨2*(b:ℝ)^2,by positivity,fun n => ?_⟩
  by_cases z : n=0
  · simp [z,rows,crossing]
  have h := omission_bound hr c mc n
  rw [prefix_identity,← weighted] at h
  have l : |crossing r n - (-1:ℤ)^c.natAbs * rows r n| ≤ b := by
    exact le_trans (le_add_of_nonneg_right (by norm_num : (0:ℤ) ≤ 2)) h
  have t : |(crossing r n:ℝ) - (-1:ℝ)^c.natAbs * (rows r n:ℝ)| ≤ (b:ℝ) := by
    exact_mod_cast l
  have p := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at p
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l₁ := mul_le_mul_of_nonneg_left n₁ (sq_nonneg (b:ℝ))
  have a : (-1:ℝ)^c.natAbs = 1 ∨ (-1:ℝ)^c.natAbs = -1 := by exact_mod_cast phase c.natAbs
  rcases a with a|a <;> rw [a] at p
  · linarith only [p,l₁,sq_nonneg (2*(crossing r n:ℝ)-rows r n)]
  linarith only [p,l₁,sq_nonneg (2*(crossing r n:ℝ)+rows r n)]

/-- On every dyadic scale, an omitted column forces the alternating
count of negative marks by row to have square at most O(n log(2n)). -/
theorem single_row_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k n : ℕ, n ≤ 2^k →
      (rows r n:ℝ)^2 ≤ A*(k+1)*n := by
  obtain ⟨K,h⟩ := major_missing hr c mc
  obtain ⟨D,hd,b⟩ := shift_bound hr c mc
  refine ⟨128*(32*(100+6*(K:ℝ))+400)+D,by positivity,fun k n le => ?_⟩
  have e := decay hr n ((100+6*(K:ℝ))*(k+1)) (by positivity)
    (fun i hi => envelope hr h k i (hi.trans le))
  linarith only [e,b n,show (0:ℝ) ≤ k*n by positivity,show 0 ≤ D*k*n by positivity]

/-- A pair of omissions eliminates the logarithmic factor, for every
positive separation and either parity of the columns. -/
theorem pair_row_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c e : ℤ) (ne : c ≠ e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, (rows r n:ℝ)^2 ≤ A*n := by
  obtain ⟨_,_,B,b⟩ := two_lines hr c e ne mc me
  have hb : (0:ℝ) ≤ B := by exact_mod_cast (abs_nonneg _).trans (b 0).1
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro h
    exact mc (occurs_at_Y r hr _ i (by omega))
  obtain ⟨K,h⟩ := upper_missing r hr _ _ miss
  obtain ⟨A,ha,a⟩ := sharp hr K h 0 B le_rfl hb (by
    intro n
    rw [zero_mul,zero_add]
    exact_mod_cast (le_abs_self _).trans (b n).1)
  obtain ⟨D,hd,z⟩ := shift_bound hr c mc
  refine ⟨128*(32*A+400)+D,by positivity,fun n => ?_⟩
  have g := decay hr n A ha (by
    intro i _
    unfold balance
    rw [sub_le_iff_le_add']
    have y := a i
    rw [add_zero] at y
    exact y)
  linarith only [g,z n]

/-- One sign sequence now suffices. The row growth hypothesis is open. -/
def rowGrowth : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t=w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
  ∀ A : ℝ, 0 ≤ A → ∃ k n : ℕ, n ≤ 2^k ∧ A*(k+1)*n < (rows r n:ℝ)^2

theorem permutation_of_row_growth (h : rowGrowth) :
    type_of% @OMA.S_oeis_a286297.main := by
  have all (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases z : k=0
      · subst k; exact all_zero_columns_Q
      choose r hr using fun i => actual_left_rays i k
      intro c
      by_contra mc
      obtain ⟨A,ha,b⟩ := single_row_bound hr c mc
      obtain ⟨j,n,le,t⟩ := h k (by omega) ih r hr A ha
      exact t.not_ge (b j n le)
  exact OMA.R_oeis_a286297_R1.main OMA.solution
    ⟨fun c v _ => all v c,fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
      fun s hs => (actual_left_diagonals s hs).2.2⟩

#print axioms Tri286.RowRate.single_row_bound
#print axioms Tri286.RowRate.pair_row_bound
#print axioms Tri286.RowRate.permutation_of_row_growth
end Tri286.RowRate

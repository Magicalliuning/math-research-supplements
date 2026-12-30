import BabaiSeressJointAverage
import BabaiSeressMatchingAverage

/-!
# 对一个原生成集短词球中的有限族做乘积扩张

若 `a*h*b=c*h*d` 且 `b≠d`，则 `h` 将 `d*b⁻¹` 的每条有向边送到
`c⁻¹*a` 的一条有向边。用互不相交的 `r` 条边检验这一条件。对所有
四元组同步平均可找到同一个 `h`。整个论证不需要输入族有公共不动点。

最后的 `counting_limit` 追踪迭代的代价。设 `u=|U|`、`n=|X|`，
该计数条件蕴含 `u^4<n^r`。得到 `u²` 个元素时，当前给 `h` 的字长
预算 `n^(6r)` 超过 `(u²)^12`。所以一个固定的多项式预算只能用
这一估计保证多项式规模的输出。这个限制只针对证明中的上界。
-/

namespace BabaiSeressFreeProduct

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressMatchingPaths BabaiSeressMatchingAverage BabaiSeressJointAverage

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem packing (b : Perm X) (r : ℕ) (enough : 3*r ≤ b.support.card) :
    ∃ A : Finset X, A.card=r ∧ ∀ x ∈ A, ∀ y ∈ A, b x≠y := by
  classical
  induction r with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨A,size,disj⟩ := ih (by omega)
    let B := A ∪ A.map b.toEmbedding ∪ A.map b.symm.toEmbedding
    have cap : B.card ≤ 3*r := by
      have h := card_union_le (A ∪ A.map b.toEmbedding) (A.map b.symm.toEmbedding)
      have g := card_union_le A (A.map b.toEmbedding)
      rw [card_map] at h g
      dsimp only [B]
      omega
    obtain ⟨z,hm,hz⟩ := exists_mem_notMem_of_card_lt_card (show B.card < b.support.card by omega)
    have zA : z∉A := fun h => hz (mem_union_left _ (mem_union_left _ h))
    have pre (x : X) (hx : x ∈ A) : b x≠z :=
      fun e => hz (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨x,hx,e⟩)))
    have post : b z∉A := fun h =>
      hz (mem_union_right _ (mem_map.mpr ⟨b z,h,b.symm_apply_apply z⟩))
    refine ⟨insert z A,by rw [card_insert_of_notMem zA,size],?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with ex|hx
    · subst x
      rcases mem_insert.mp hy with ey|hy
      · subst y
        exact Perm.mem_support.mp hm
      · exact fun e => post (e.symm ▸ hy)
    · rcases mem_insert.mp hy with ey|hy
      · subst y
        exact pre x hx
      · exact disj x hx y hy

private theorem matching (b : Perm X) {r : ℕ} (enough : 3*r ≤ b.support.card) :
    ∃ v : Tuple r X, ∀ i, b (v (.inl i))=v (.inr i) := by
  classical
  obtain ⟨A,sz,gap⟩ := packing b r enough
  obtain ⟨l⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin r) ≤ Fintype.card A by simp [sz])
  let v : Fin r ⊕ Fin r → X := Sum.elim (fun i => (l i).val) (fun i => b (l i).val)
  have inj : Injective v := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (l.injective (Subtype.ext e))
    · exact (gap _ (l j).2 _ (l i).2 e.symm).elim
    · exact (gap _ (l i).2 _ (l j).2 e).elim
    · exact congrArg Sum.inr (l.injective (Subtype.ext (b.injective e)))
  exact ⟨⟨v,inj⟩,fun _ => rfl⟩

theorem injective_insert {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {r : ℕ} (U : Finset (alternatingGroup X)) (space : 2*r+2≤Fintype.card X)
    (room : U.card^4*(Fintype.card X^r+1)<(Fintype.card X).descFactorial (2*r))
    (apart : ∀ b d : U, b≠d → 3*r ≤ ((d.val*b.val⁻¹ : alternatingGroup X) : Perm X).support.card) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^(6*r)) h ∧
      Injective (fun ab : U × U => ab.1.val*h*ab.2.val) := by
  classical
  let Y := Tuple r X
  let I := (U × U) × {p : U × U // p.1≠p.2}
  let n := Fintype.card X
  let m := Fintype.card Y
  have size : m=n.descFactorial (2*r) := by simp [m,Y,n,two_mul]
  have : Nonempty Y := Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have move (x y : Y) : ∃ h : alternatingGroup X, Short S m h ∧ h • x=y := by
    obtain ⟨g,hg⟩ := tuple_transporter (by simpa [two_mul] using space) x y
    obtain ⟨h,cost,hit⟩ := short_transporter gen x g
    exact ⟨h,cost,hit.trans hg⟩
  let a (i : I) : Perm X := (i.1.2.val⁻¹*i.1.1.val : alternatingGroup X)
  let b (i : I) : Perm X := (i.2.val.2.val*i.2.val.1.val⁻¹ : alternatingGroup X)
  choose v hv using fun i : I => matching (b i) (apart _ _ i.2.2)
  let B (i : I) := edges (a i) r
  obtain ⟨h,cost,bound⟩ := short_simultaneous_hits (show Short S 0 1 from fun x => by simp)
    (fun ha hb => short_mul ha hb) move v B
  have count : Fintype.card I ≤ U.card^4 := by
    have z := Fintype.card_subtype_le (fun p : U × U => p.1≠p.2)
    dsimp only [I]; rw [Fintype.card_prod]
    calc
      _ ≤ Fintype.card (U × U)*Fintype.card (U × U) := Nat.mul_le_mul_left _ z
      _ = _ := by simp only [Fintype.card_prod,Fintype.card_coe]; ring
  have cap (i : I) : (B i).card ≤ n^r := (edges_card (a i) r).trans
    (Nat.pow_le_pow_left (card_le_univ _) _)
  have total : (∑ i, (B i).card)+Fintype.card I ≤ U.card^4*(n^r+1) := calc
    _ ≤ (∑ _i : I, n^r)+Fintype.card I := Nat.add_le_add_right (sum_le_sum (fun i _ => cap i)) _
    _ = Fintype.card I*(n^r+1) := by simp [Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_right _ count
  have sep := zero_hits (f := fun i => h • v i) B
    (show (∑ i, (B i).card)+Fintype.card I < m from size.symm ▸ total.trans_lt room) bound
  refine ⟨h,short_mono ?_ cost,?_⟩
  · have le : m ≤ n^(2*r) := size ▸ Nat.descFactorial_le_pow ..
    change m*m^2 ≤ n^(6*r)
    calc
      _ ≤ n^(2*r)*(n^(2*r))^2 := by gcongr
      _ = _ := by rw [← pow_succ',← pow_mul]; congr 1; ring
  · rintro ⟨u,w⟩ ⟨c,d⟩ e
    change u.val*h*w.val=c.val*h*d.val at e
    have same : w=d := by
      by_contra diff
      let i : I := ((u,c),⟨(w,d),diff⟩)
      have eq : a i*(h : Perm X)=(h : Perm X)*b i := by
        apply congrArg Subtype.val (show (c.val⁻¹*u.val)*h=h*(d.val*w.val⁻¹) from ?_)
        calc
          _ = c.val⁻¹*(u.val*h*w.val)*w.val⁻¹ := by group
          _ = _ := by rw [e]; group
      have hit : h • v i ∈ B i := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,fun j => ?_⟩
        change a i ((h : Perm X) (v i (.inl j)))=(h : Perm X) (v i (.inr j))
        exact (congrArg (fun f : Perm X => f (v i (.inl j))) eq).trans
          (congrArg (h : Perm X) (hv i j))
      exact sep i hit
    subst d
    exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel e))) rfl

private theorem polynomial_room {n D u : ℕ} (big : 96*D+48 ≤ n) (small : u ≤ n^D) :
    u^4*(n^(8*D+4)+1)<n.descFactorial (2*(8*D+4)) := by
  let k := 4*D+2
  let d := n+1-4*k
  have hk : 2*k=8*D+4 := by dsimp [k]; omega
  have twice : n≤2*d := by dsimp [d,k]; omega
  have pow4 : n^4 ≤ 16*d^4 := by
    calc
      _ ≤ (2*d)^4 := Nat.pow_le_pow_left twice _
      _ = _ := by ring
  have nd : n^3 ≤ d^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16)
    exact (Nat.mul_le_mul_right (n^3) (show 16≤n by omega)).trans
      (by simpa only [← pow_succ'] using pow4)
  have near : n^(3*k) ≤ n.descFactorial (4*k) := by
    calc
      _ = (n^3)^k := pow_mul ..
      _ ≤ (d^4)^k := Nat.pow_le_pow_left nd k
      _ = d^(4*k) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_sub_le_descFactorial ..
  have pos : 0<n^(2*k) := pow_pos (by omega) _
  have more : n^(2*k)+1 < n*n^(2*k) := by
    have three := Nat.mul_le_mul_right (n^(2*k)) (show 3≤n by omega)
    omega
  rw [← hk,show 2*(2*k)=4*k by ring]
  calc
    _ ≤ (n^D)^4*(n^(2*k)+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 4)
    _ < (n^D)^4*(n*n^(2*k)) := Nat.mul_lt_mul_of_pos_left more (pow_pos (pow_pos (by omega) _) _)
    _ = n^(D*4+(2*k+1)) := by rw [pow_add,pow_mul n D 4,pow_succ' n (2*k)]
    _ ≤ n^(3*k) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    _ ≤ _ := near

/-- Fixed `D` works simultaneously for every family of size at most `n^D`,
with no common fixed point or common cycle structure required. -/
theorem quarter_or_square {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {D L : ℕ} (big : 96*D+48 ≤ Fintype.card X) (U : Finset (alternatingGroup X))
    (small : U.card ≤ Fintype.card X^D) (cost : ∀ u ∈ U, Short S L u) :
    (∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧
      4*(w : Perm X).support.card≤Fintype.card X) ∨
    ∃ h : alternatingGroup X, Short S (Fintype.card X^(48*D+24)) h ∧
      Injective (fun ab : U × U => ab.1.val*h*ab.2.val) ∧
      ∀ ab : U × U, Short S (2*L+Fintype.card X^(48*D+24)) (ab.1.val*h*ab.2.val) := by
  classical
  by_cases seed : ∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧
      4*(w : Perm X).support.card≤Fintype.card X
  · exact Or.inl seed
  right
  push Not at seed
  have apart (b d : U) (diff : b≠d) :
      3*(8*D+4) ≤ ((d.val*b.val⁻¹ : alternatingGroup X) : Perm X).support.card := by
    have nz : d.val*b.val⁻¹≠1 := fun eq => diff (Subtype.ext (mul_inv_eq_one.mp eq).symm)
    have len : Short S (2*L) (d.val*b.val⁻¹) := by
      simpa only [two_mul] using short_mul (cost _ d.2) (short_inv (cost _ b.2))
    have greater := seed _ nz len
    omega
  obtain ⟨h,len,inj⟩ := injective_insert gen U (by omega) (polynomial_room big small) apart
  rw [show 6*(8*D+4)=48*D+24 by ring] at len
  exact ⟨h,len,inj,fun ab => short_mono (by omega) (short_mul (short_mul (cost _ ab.1.2) len) (cost _ ab.2.2))⟩

/-- Limitation of the sufficient counting inequality in `injective_insert`.
The right side is the certified budget, not a lower bound on the true
length of a separating word. -/
theorem counting_limit {n u r : ℕ}
    (room : u^4*(n^r+1)<n.descFactorial (2*r)) : (u^2)^12 < n^(6*r) := by
  have cap := room.trans_le (Nat.descFactorial_le_pow n (2*r))
  rw [two_mul,pow_add] at cap
  have strict : u^4<n^r := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul bad (Nat.le_succ _) )) cap
  calc
    _ = (u^4)^6 := by ring
    _ < (n^r)^6 := Nat.pow_lt_pow_left strict (by decide)
    _ = _ := by rw [← pow_mul,Nat.mul_comm r 6]

end BabaiSeressFreeProduct

#print axioms BabaiSeressFreeProduct.injective_insert
#print axioms BabaiSeressFreeProduct.quarter_or_square
#print axioms BabaiSeressFreeProduct.counting_limit

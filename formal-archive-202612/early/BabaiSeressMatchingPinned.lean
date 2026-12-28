import BabaiSeressMatchingMarker

/-!
# 保留指定循环的同时对补集平均

在原来的生成集上同时搬运标记元组与补集元组，以此控制逐点稳定子
中每次搬运的词长。限制到补集的置换通过逐点相等与原置换对应。

固定正比例不动点这一条件结论已有题库研究笔记。相关的短词平均方法见
Bamberg–Gill–Hayes–Helfgott–Seress–Spiga, *Bounds on the diameter of
Cayley graphs of the symmetric group*, Theorem 3.3。下面给出一条使用
有限元组平均、原生成集字长和显式非恒等见证的 Lean 证明。
-/

namespace BabaiSeressMatchingPinned

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressMatchingPaths BabaiSeressMatchingAverage BabaiSeressMatchingMarker

variable {X : Type*} [Fintype X] [DecidableEq X]

private abbrev pins {q : ℕ} (v : Tuple q X) := univ.map v

private abbrev Outside {q : ℕ} (v : Tuple q X) := {x : X // x ∉ pins v}

omit [Fintype X] [DecidableEq X] in
private theorem avoids {q : ℕ} {v : Tuple q X} {p : Perm X}
    {r : Perm (Fin q ⊕ Fin q)} (onPins : ∀ j, p (v j)=v (r j)) :
    ∀ x : X, x ∉ pins v → p x ∉ pins v := by
  intro x hx hp
  obtain ⟨j, _, eq⟩ := mem_map.mp hp
  apply hx
  refine mem_map.mpr ⟨r.symm j, mem_univ _, p.injective ?_⟩
  simpa only [onPins, Equiv.apply_symm_apply] using eq

private def joint {q s : ℕ} (v : Tuple q X) (u : Tuple s (Outside v)) :
    ((Fin q ⊕ Fin q) ⊕ (Fin s ⊕ Fin s)) ↪ X where
  toFun := Sum.elim v (fun i => (u i).val)
  inj' := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (v.injective eq)
    · exact ((u j).2 (mem_map.mpr ⟨i, mem_univ _, eq⟩)).elim
    · exact ((u i).2 (mem_map.mpr ⟨j, mem_univ _, eq.symm⟩)).elim
    · exact congrArg Sum.inr (u.injective (Subtype.ext eq))

private def Lift {S : Set (alternatingGroup X)} {q : ℕ} (v : Tuple q X)
    (k : ℕ) (p : Perm (Outside v)) : Prop :=
  ∃ h : alternatingGroup X, Short S k h ∧ (∀ j, (h : Perm X) (v j)=v j) ∧
    ∀ x : Outside v, (h : Perm X) x=(p x : X)

private theorem lift_move {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {q s : ℕ} (v : Tuple q X) (room : 2*q+2*s+2 ≤ Fintype.card X)
    (u w : Tuple s (Outside v)) :
    ∃ p, Lift (S := S) v (Fintype.card X^(2*q+2*s)) p ∧ p • u=w := by
  classical
  obtain ⟨k, moves⟩ := tuple_transporter (by simpa [two_mul] using room)
    (joint v u) (joint v w)
  obtain ⟨h, cost, hit⟩ := short_transporter gen (joint v u) k
  have same := hit.trans moves
  have fixed (j) : (h : Perm X) (v j)=v j := DFunLike.congr_fun same (.inl j)
  let p := (h : Perm X).subtypePermOfFintype (avoids (v := v) (r := 1) fixed)
  refine ⟨p, ⟨h, short_mono ?_ cost, fixed, fun _ => rfl⟩, ?_⟩
  · simp only [Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, two_mul]
    exact Nat.descFactorial_le_pow ..
  · ext j
    exact DFunLike.congr_fun same (.inr j)

private theorem lift_mul {S : Set (alternatingGroup X)} {q : ℕ} {v : Tuple q X}
    {i j g k} (hg : Lift (S := S) v i g) (hk : Lift (S := S) v j k) :
    Lift (S := S) v (i+j) (g*k) := by
  obtain ⟨a,ca,fa,ra⟩ := hg
  obtain ⟨b,cb,fb,rb⟩ := hk
  exact ⟨a*b,short_mul ca cb,fun x => (congrArg (a : Perm X) (fb x)).trans (fa x),
    fun x => (congrArg (a : Perm X) (rb x)).trans (ra (k x))⟩

private theorem support_outside {q : ℕ} (v : Tuple q X) {p : Perm X} {a : Perm (Outside v)}
    (agree : ∀ x : Outside v, p x=(a x : X)) :
    a.support.card=(p.support \ pins v).card := by
  classical
  have e : a.support.map (Function.Embedding.subtype (· ∉ pins v)) = p.support \ pins v := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨mem_support.mpr (fun eq =>
        mem_support.mp hy (Subtype.ext ((agree y).symm.trans eq))), y.2⟩
    · intro hx
      obtain ⟨hm, ho⟩ := mem_sdiff.mp hx
      let y : Outside v := ⟨x,ho⟩
      exact mem_map.mpr ⟨y, mem_support.mpr (fun eq =>
        mem_support.mp hm ((agree y).trans (congrArg Subtype.val eq))), rfl⟩
  rw [← e, card_map]

private theorem pinned_average {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {q s C : ℕ} (v : Tuple q X) (pos : 0<C) (scale : 64*C ≤ s)
    (room : 2*s ≤ Fintype.card (Outside v))
    (transport : 2*q+2*s+2 ≤ Fintype.card X) {a b : Perm (Outside v)}
    (aa : a*a=1) (bb : b*b=1)
    (density : C*b.support.card+Fintype.card (Outside v) ≤ C*Fintype.card (Outside v)) :
    ∃ h : Perm (Outside v),
      Lift (S := S) v (Fintype.card X^(2*q+2*s)*
        (2*(Fintype.card (Outside v)).descFactorial (2*s)^3)) h ∧
      16*((a*(h*b*h⁻¹))^((128*s).factorial)).support.card ≤ Fintype.card (Outside v) := by
  classical
  have : Nonempty (Tuple s (Outside v)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)
  exact short_few_long_periods_exact pos scale room
    (show Lift (S := S) v 0 1 from ⟨1,fun x => by simp,fun _ => rfl,fun _ => rfl⟩)
    (fun hg hk => lift_mul hg hk) (lift_move gen v transport) aa bb density

def conjugatorCost (n q s : ℕ) : ℕ :=
  n^(2*q+2*s)*(2*(n^(2*s))^3)+n^(2*q)

/-- The same word has both a surviving cycle and small support. -/
theorem quarter_with_marker {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) {t : alternatingGroup X} {K C s E q : ℕ}
    (tc : Short S K t) (ne : t ≠ 1) (tt : t*t=1) (pos : 0<C) (scale : 64*C ≤ s)
    (expo : E=(128*s).factorial) (qp : 0<q) (survives : ¬q ∣ E)
    (space : 2*s+2+2*q ≤ Fintype.card X) (large : 16*q ≤ Fintype.card X)
    (density : C*(t : Perm X).support.card+Fintype.card X ≤ C*Fintype.card X) :
    ∃ w : alternatingGroup X, w ≠ 1 ∧
      Short S ((2*K+2*conjugatorCost (Fintype.card X) q s)*E) w ∧
      4*(w : Perm X).support.card ≤ Fintype.card X := by
  classical
  let n := Fintype.card X
  let p : Perm X := t
  have ep : 0<E := expo ▸ Nat.factorial_pos _
  have pp : p*p=1 := congrArg Subtype.val tt
  by_cases enough : 2*q ≤ p.support.card
  · obtain ⟨v,pairs⟩ := disjoint_pairs p pp enough
    let Y := Outside v
    let m := Fintype.card Y
    have pc : (pins v).card=2*q := by simp [pins, two_mul]
    have count : m+2*q=n := by
      have le : (pins v).card ≤ n := card_le_univ _
      change Fintype.card {x : X // x ∉ pins v}+2*q=Fintype.card X
      rw [Fintype.card_subtype_compl (fun x => x ∈ pins v), Fintype.card_coe, pc]
      omega
    have room : 2*s ≤ m := by change 2*s+2+2*q ≤ n at space; omega
    have transport : 2*q+2*s+2 ≤ n := by omega
    obtain ⟨u,uc,onPins⟩ := short_marker gen (by omega) v
    have sw (i : Fin q) : p (v (.inr i))=v (.inl i) := by
      rw [← pairs, ← mul_apply, pp, one_apply]
    let flip : Perm (Fin q ⊕ Fin q) := Equiv.sumComm _ _
    have onPair (j) : p (v j)=v (flip j) := by cases j with
      | inl i => exact pairs i
      | inr i => exact sw i
    let a : Perm Y := p.subtypePermOfFintype (avoids onPair)
    let k : Perm Y := (u : Perm X).subtypePermOfFintype (avoids onPins)
    let b := k*a*k⁻¹
    have aa : a*a=1 := by
      ext x
      exact congrArg (fun d : Perm X => d x.val) pp
    have bb : b*b=1 := by
      rw [show b*b=k*(a*a)*k⁻¹ by dsimp [b]; group, aa]; simp
    have allMoved : pins v ⊆ p.support := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      apply Perm.mem_support.mpr
      rw [onPair]
      apply v.injective.ne
      cases j <;> simp [flip]
    have supp := support_outside v (p := p) (a := a) (fun _ => rfl)
    rw [card_sdiff_of_subset allMoved, pc] at supp
    have size : a.support.card+2*q=p.support.card := by omega
    have sameSize : b.support.card=a.support.card := by simp [b, support_conj]
    have dens : C*b.support.card+m ≤ C*m := by
      rw [sameSize]
      change C*p.support.card+n ≤ C*n at density
      rw [← count, ← size] at density
      simp only [Nat.mul_add] at density
      omega
    obtain ⟨d,⟨h,hc,hfix,agree⟩,small⟩ :=
      pinned_average gen v pos scale room transport aa bb dens
    let H := h*u
    let z := t*(H*t*H⁻¹)
    let z' := a*(d*b*d⁻¹)
    have mark (j) : (H : Perm X) (v j) = v (rotation q j) :=
      (congrArg (h : Perm X) (onPins j)).trans (hfix _)
    have alive : z^E ≠ 1 := fun eq =>
      marker_survives_of_not_dvd pp qp survives v pairs mark (congrArg Subtype.val eq)
    have hinv (x : Y) : (h : Perm X)⁻¹ x=(d⁻¹ x : X) := by
      apply (h : Perm X).injective
      simpa using (agree (d⁻¹ x)).symm
    have kinv (x : Y) : (u : Perm X)⁻¹ x=(k⁻¹ x : X) := by
      apply (u : Perm X).injective
      change (u : Perm X) ((u : Perm X)⁻¹ x) = (k (k⁻¹ x) : X)
      simp
    have za (x : Y) : (z : Perm X) x=(z' x : X) := by
      change p ((h : Perm X) ((u : Perm X) (p ((u : Perm X)⁻¹ ((h : Perm X)⁻¹ x)))))=_
      rw [hinv,kinv]
      change p ((h : Perm X) ((k (a (k⁻¹ (d⁻¹ x)))) : X))=_
      rw [agree]
      rfl
    have agreePow (e : ℕ) (x : Y) : ((z : Perm X)^e) x=((z'^e) x : X) := by
      induction e with
      | zero => rfl
      | succ e ih => rw [pow_succ', pow_succ' z', mul_apply, mul_apply, ih, za]
    have outsideCard := support_outside v (agreePow E)
    have split := card_sdiff_add_card_inter ((z : Perm X)^E).support (pins v)
    have cap : (((z : Perm X)^E).support ∩ pins v).card ≤ (pins v).card :=
      card_le_card inter_subset_right
    have sb : 16*(z'^E).support.card ≤ m := expo ▸ small
    have support : 4*((z^E : alternatingGroup X) : Perm X).support.card ≤ n := by
      change 4*((z : Perm X)^E).support.card ≤ n
      change 16*q ≤ n at large
      omega
    have wordlen : Short S (conjugatorCost n q s) H := by
      apply short_mono _ (short_mul hc uc)
      dsimp only [conjugatorCost]
      have capD : m.descFactorial (2*s) ≤ n^(2*s) :=
        (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _)
      change n^(2*q+2*s)*(2*m.descFactorial (2*s)^3)+n^(2*q) ≤ _
      gcongr
    have zc : Short S (2*K+2*conjugatorCost n q s) z :=
      short_mono (by omega) (short_mul tc (short_mul (short_mul wordlen tc) (short_inv wordlen)))
    have powers (e : ℕ) : Short S ((2*K+2*conjugatorCost n q s)*e) (z^e) := by
      induction e with
      | zero => intro x; simp
      | succ e ih => simpa only [pow_succ,Nat.mul_succ] using short_mul ih zc
    exact ⟨z^E,alive,powers E,support⟩
  · refine ⟨t,ne,short_mono ?_ tc,?_⟩
    · exact (show K ≤ 2*K+2*conjugatorCost n q s by omega).trans (Nat.le_mul_of_pos_right _ ep)
    · change 4*p.support.card ≤ n
      change 16*q ≤ n at large
      omega

theorem quarter_of_dense_involution {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) {t : alternatingGroup X} {K C s E : ℕ}
    (tc : Short S K t) (ne : t ≠ 1) (tt : t*t=1) (pos : 0<C) (scale : 64*C ≤ s)
    (expo : E=(128*s).factorial)
    (space : 8*C*s+2*(E+1) ≤ Fintype.card X) (large : 16*(E+1) ≤ Fintype.card X)
    (density : C*(t : Perm X).support.card+Fintype.card X ≤ C*Fintype.card X) :
    ∃ w : alternatingGroup X, w ≠ 1 ∧
      Short S ((2*K+2*conjugatorCost (Fintype.card X) (E+1) s)*E) w ∧
      4*(w : Perm X).support.card ≤ Fintype.card X := by
  have ep : 0<E := expo ▸ Nat.factorial_pos _
  have le := Nat.mul_le_mul_right s (show 4≤8*C by omega)
  exact quarter_with_marker gen tc ne tt pos scale expo (by omega)
    (fun h => (Nat.not_succ_le_self E) (Nat.le_of_dvd ep h)) (by omega) large density

/-- For fixed density parameter `C` the displayed bound is polynomial in `n`
and in the original cost `K` of the involution. -/
theorem diameter_of_dense_involution {n K C : ℕ} {S : Set (alternatingGroup (Fin n))}
    (gen : Subgroup.closure S=⊤) {t : alternatingGroup (Fin n)}
    (tc : Short S K t) (ne : t≠1) (tt : t*t=1) (pos : 0<C)
    (density : C*(t : Perm (Fin n)).support.card+n ≤ C*n) :
    let s := 64*C
    let E := (128*s).factorial
    let H := conjugatorCost n (E+1) s
    400 ≤ n → 8*C*s+2*(E+1) ≤ n → 16*(E+1) ≤ n →
      (BabaiSeressConjectures.cayleyGraph S).diam ≤
        n*(4*((2*K+2*H)*E+2*(2*n^6+n^3))*n^12+2*n^3) := by
  dsimp only
  intro hn space large
  obtain ⟨w,wn,wc,ws⟩ := quarter_of_dense_involution gen tc ne tt pos le_rfl rfl
    (by simpa only [Fintype.card_fin] using space)
    (by simpa only [Fintype.card_fin] using large)
    (by simpa only [Fintype.card_fin] using density)
  obtain ⟨c,cycle,cc⟩ := BabaiSeressQuarterSupport.three_cycle_of_quarter_support gen
    (by simpa only [Fintype.card_fin] using hn) w wc wn ws
  have bound := diameter_of_one_short_three_cycle gen (by simp only [Fintype.card_fin]; omega) cycle cc
  rw [Fintype.card_fin] at bound ws
  exact bound.trans (by gcongr; omega)

end BabaiSeressMatchingPinned

#print axioms BabaiSeressMatchingPinned.quarter_of_dense_involution
#print axioms BabaiSeressMatchingPinned.diameter_of_dense_involution

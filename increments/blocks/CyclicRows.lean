import Fill
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- begin HoleTransfer
section
/-!
Correcting a prescribed weight difference with a bounded number of
ordinary two-row swaps. Liuning Peng with OpenAI Codex.
-/
namespace DenseRows
open Finset
abbrev Bag := Multiset ℕ
variable {A B : Bag} {K d r L : ℕ}

def holes (K : ℕ) (A : Bag) := ((range (K+1)).filter (· ∉ A)).card

lemma matched (h : holes K A+holes K B+d ≤ K) :
    ∃ b, b+d ∈ A ∧ b ∈ B := by
  by_contra! no
  let T := range (K+1-d)
  let S := T.filter (· ∈ B)
  have image : S.image (· + d) ⊆ (range (K+1)).filter (· ∉ A) := by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨bt,be⟩ := mem_filter.mp hb
    have := mem_range.mp bt
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun ba => no b ba be⟩
  have good : S.card ≤ holes K A := by
    have c := card_le_card image
    rw [card_image_of_injective _ (fun x y e => Nat.add_right_cancel e)] at c
    exact c
  have miss : (T.filter (· ∉ B)).card ≤ holes K B := by
    apply card_le_card;intro i hi
    obtain ⟨it,ib⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨range_mono (Nat.sub_le _ _) it,ib⟩
  have eq : S.card+(T.filter (· ∉ B)).card=K+1-d := by
    unfold S; rw [card_filter_add_card_filter_not];exact card_range _
  omega

lemma changed (K x y : ℕ) (A : Bag) :
    holes K (y ::ₘ A) ≤ holes K (x ::ₘ A)+1 := by
  let S := (range (K+1)).filter (· ∉ x ::ₘ A)
  have sub : (range (K+1)).filter (· ∉ y ::ₘ A) ⊆ insert x S := by
    intro u hu
    obtain ⟨uk,no⟩ := mem_filter.mp hu
    by_cases ux : u=x
    · exact mem_insert.mpr (.inl ux)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨uk,fun h =>
        no (Multiset.mem_cons.mpr (.inr ((Multiset.mem_cons.mp h).resolve_left ux)))⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

/-- Exchange d units of weight, using at most r swaps of individual
items. Equal size of the two input bags is unnecessary. -/
theorem transfer (space : holes K A+holes K B+2*r+L ≤ K+2) (small : d≤r*L) :
    ∃ U V : Bag, U+V=A+B ∧ U.card=A.card ∧ V.card=B.card ∧
      U.sum+d=A.sum ∧ V.sum=B.sum+d ∧
      holes K U ≤ holes K A+r ∧ holes K V ≤ holes K B+r := by
  induction r generalizing A B d with
  | zero =>
    have : d=0 := by simpa using small
    exact ⟨A,B,by simp [this]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at small
    let t := min d L
    obtain ⟨x,hx,hb⟩ := matched (A:=A) (B:=B) (K:=K) (d:=t) (by unfold t;omega)
    obtain ⟨A',ea⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨B',eb⟩ := Multiset.exists_cons_of_mem hb
    have ma := changed K (x+t) x A'
    have mb := changed K x (x+t) B'
    rw [ea,eb] at space ⊢
    obtain ⟨U,V,tot,cu,cv,wu,wv,hu,hv⟩ :=
      ih (A:=x ::ₘ A') (B:=(x+t) ::ₘ B') (d:=d-t) (by omega) (by unfold t;omega)
    refine ⟨U,V,?_,?_,?_,?_,?_,by omega,by omega⟩
    · rw [tot]
      simp only [← Multiset.singleton_add];ac_rfl
    · simpa only [Multiset.card_cons] using cu
    · simpa only [Multiset.card_cons] using cv
    · rw [Multiset.sum_cons] at wu ⊢;unfold t at *;omega
    · rw [Multiset.sum_cons] at wv ⊢;unfold t at *;omega
end DenseRows
end


-- begin DenseBalance
section
/-!
One row carries the outstanding difference to a row on the other
side of the target. Each row participates in at most two transfers.
Liuning Peng with OpenAI Codex.
-/
namespace DenseRows
open Finset
abbrev Pool := Multiset Bag
variable {A B : Bag} {X : Pool} {K n c m r L h : ℕ}

structure Close (n c K h : ℕ) (A : Bag) : Prop where
  size : A.card=n
  low : c ≤ A.sum+K
  high : A.sum ≤ c+K
  miss : holes K A ≤ h

lemma carry (step : K≤r*L) (space : 2*h+3*r+L ≤ K+2)
    (a : Close n c K (h+r) A) (b : Close n c K h B)
    (cross : (A.sum≤c ∧ c≤B.sum) ∨ (B.sum≤c ∧ c≤A.sum) ∨ A.sum=c) :
    ∃ U V : Bag, U+V=A+B ∧ U.card=n ∧ U.sum=c ∧ Close n c K (h+r) V := by
  have am := a.miss
  have bm := b.miss
  have al := a.low
  have ah := a.high
  have bl := b.low
  have bh := b.high
  rcases cross with ⟨ax,bx⟩|⟨bx,ax⟩|eq
  · obtain ⟨V,U,tot,cv,cu,wv,wu,hv,_⟩ :=
      transfer (A:=B) (B:=A) (d:=c-A.sum) (r:=r) (L:=L) (K:=K) (by omega) (by omega)
    exact ⟨U,V,by rw [add_comm,tot,add_comm],cu.trans a.size,by omega,
      cv.trans b.size,by omega,by omega,by omega⟩
  · obtain ⟨U,V,tot,cu,cv,wu,wv,_,hv⟩ :=
      transfer (A:=A) (B:=B) (d:=A.sum-c) (r:=r) (L:=L) (K:=K) (by omega) (by omega)
    exact ⟨U,V,tot,cu.trans a.size,by omega,cv.trans b.size,by omega,by omega,by omega⟩
  · exact ⟨A,B,rfl,a.size,eq,b.size,bl,bh,by omega⟩

private lemma opposite (many : 1≤X.card) (tot : A.sum+X.sum.sum=c*(X.card+1)) :
    ∃ B ∈ X, (A.sum≤c ∧ c≤B.sum) ∨ (B.sum≤c ∧ c≤A.sum) ∨ A.sum=c := by
  by_contra! bad
  have up : ∀ P : Pool, (∀ B ∈ P, B.sum≤c) → P.sum.sum ≤ c*P.card := by
    intro P
    induction P using Multiset.induction_on with
    | empty => simp
    | cons B P ih =>
      intro h
      have := h B (by simp)
      have := ih (fun Y hy => h Y (by simp [hy]))
      rw [Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ]
      omega
  have low : ∀ P : Pool, (∀ B ∈ P, c≤B.sum) → c*P.card ≤ P.sum.sum := by
    intro P
    induction P using Multiset.induction_on with
    | empty => simp
    | cons B P ih =>
      intro h
      have := h B (by simp)
      have := ih (fun Y hy => h Y (by simp [hy]))
      rw [Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ]
      omega
  rw [Nat.mul_succ] at tot
  obtain ⟨Y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp many
  have := bad Y hy
  rcases lt_trichotomy A.sum c with lt|eq|gt
  · have := up X (fun B hb => by have := bad B hb;omega)
    omega
  · omega
  · have := low X (fun B hb => by have := bad B hb;omega)
    omega

/-- The new carrier comes from a previously untouched row. -/
theorem chain (step : K≤r*L) (space : 2*h+3*r+L ≤ K+2)
    (a : Close n c K (h+r) A) (ok : ∀ B ∈ X, Close n c K h B)
    (tot : A.sum + X.sum.sum = c*(X.card+1)) :
    ∃ G : Fin (X.card+1) → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧
      ∑ i, G i=A+X.sum := by
  induction X using Multiset.strongInductionOn generalizing A with
  | _ X ih =>
    by_cases z : X=0
    · subst X
      simp only [Multiset.sum_zero,add_zero,Multiset.card_zero,zero_add,mul_one] at tot
      have one : ∃ G : Fin 1 → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧ ∑ i, G i=A :=
        ⟨fun _ => A,fun _ => ⟨a.size,tot⟩,by simp only [sum_const,card_univ,Fintype.card_fin,one_nsmul]⟩
      rw [Multiset.sum_zero,add_zero]
      exact one
    have many : 1≤X.card := by
      by_contra! bad;exact z (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨B,hb,cross⟩ := opposite many tot
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨U,V,uv,cu,wu,cv⟩ := carry step space a (ok B hb) cross
    have sub (Y) (hy : Y∈R) := ok Y (by rw [eq];simp [hy])
    have e := congrArg Multiset.sum uv
    rw [Multiset.sum_add,Multiset.sum_add] at e
    rw [eq,Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ] at tot
    obtain ⟨F,g,f⟩ := ih R (by rw [eq]; exact Multiset.lt_cons_self _ _) cv sub (by omega)
    rw [eq,Multiset.card_cons,Multiset.sum_cons]
    refine ⟨Fin.cons U F,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro cu wu
      | succ j => simpa using g j
    · rw [Fin.sum_univ_succ];simp [f,← add_assoc,uv]

/-- A sufficient criterion for arbitrary inventories. It does not require
monotone multiplicities. Each input row has at most h missing labels. -/
theorem equalize (hm : 1≤m) (step : K≤r*L) (space : 2*h+3*r+L ≤ K+2)
    (F : Fin m → Bag) (ok : ∀ i, Close n c K h (F i))
    (total : (∑ i, F i).sum=c*m) :
    ∃ G : Fin m → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧
      ∑ i, G i=∑ i, F i := by
  let P := (univ : Finset (Fin m)).val.map F
  have card : P.card=m := by simp [P]
  have cover : P.sum=∑ i, F i := rfl
  obtain ⟨A,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<P.card by omega)
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem ha
  have src (B) (hb : B∈P) : Close n c K h B := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact ok i
  have a := src A ha
  have p : Close n c K (h+r) A := ⟨a.size,a.low,a.high,a.miss.trans (by omega)⟩
  rw [e,Multiset.card_cons] at card
  rw [e,Multiset.sum_cons] at cover
  have g := chain step space p (X:=X) (fun B hb => src B (by rw [e];simp [hb]))
    (by rw [← Multiset.sum_add,cover,card,total])
  rwa [card,cover] at g
end DenseRows
end


-- begin CyclicCounts
section
/-!
Cyclic distribution of a sorted histogram, written as differences of
rounded cumulative counts. Liuning Peng with OpenAI Codex.
-/
namespace DenseRows
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {K n m c h t : ℕ}

def atRank (y : ℕ → ℕ) (i : Fin m) (v : ℕ) :=
  ((∑ a ∈ range v, y a)+i.val)/m

def quota (y : ℕ → ℕ) (i : Fin m) (v : ℕ) := atRank y i (v+1)-atRank y i v

def deal (K : ℕ) (y : ℕ → ℕ) (i : Fin m) := countMultiset K (quota y i)

lemma rank_step (y : ℕ → ℕ) (i : Fin m) (v : ℕ) :
    quota y i v + atRank y i v = atRank y i (v+1) := by
  apply Nat.sub_add_cancel
  unfold atRank
  rw [sum_range_succ];exact Nat.div_le_div_right (by omega)

lemma rotated (hm : 1≤m) (u : ℕ) : ∑ i : Fin m, (u+i.val)/m=u := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (u+i)/m) m]
  induction u with
  | zero =>
    apply sum_eq_zero;intro i hi
    have := mem_range.mp hi
    exact Nat.div_eq_of_lt (by omega)
  | succ u ih =>
    have e := (sum_range_succ' (fun i => (u+i)/m) m).symm.trans
      (sum_range_succ (fun i => (u+i)/m) m)
    rw [Nat.add_div_right u hm,ih,Nat.add_zero] at e
    have a : ∑ i ∈ range m, (u+1+i)/m=∑ i ∈ range m, (u+(i+1))/m :=
      sum_congr rfl fun i _ => by rw [show u+1+i=u+(i+1) by omega]
    rw [a]
    omega

lemma quota_stock (hm : 1≤m) (y : ℕ → ℕ) (v : ℕ) : ∑ i : Fin m, quota y i v = y v := by
  have e := sum_congr (s₁:=univ) rfl (fun i (_ : i ∈ (univ : Finset (Fin m))) => rank_step y i v)
  rw [sum_add_distrib] at e
  have val (w) : ∑ i : Fin m, atRank y i w = ∑ a ∈ range w, y a := rotated hm _
  rw [val,val,sum_range_succ] at e
  omega

lemma inventory (hm : 1≤m) (K : ℕ) (y : ℕ → ℕ) :
    ∑ i : Fin m, deal K y i = countMultiset K y := by
  unfold deal countMultiset
  rw [sum_comm]
  apply sum_congr rfl;intro v _
  rw [Fill.pool,quota_stock hm]

lemma rank_sum (y : ℕ → ℕ) (i : Fin m) (v : ℕ) :
    ∑ a ∈ range v, quota y i a = atRank y i v := by
  induction v with
  | zero => simp [atRank,Nat.div_eq_of_lt i.isLt]
  | succ v ih => rw [sum_range_succ,ih,add_comm,rank_step]

lemma last (y : ℕ → ℕ) (mass : ∑ v ∈ range (K+1), y v=n*m) (i : Fin m) :
    atRank y i (K+1)=n := by
  unfold atRank
  rw [mass,add_comm,Nat.add_mul_div_right _ _ (show 0<m by have := i.isLt;omega),
    Nat.div_eq_of_lt i.isLt,zero_add]

lemma row_size (y : ℕ → ℕ) (mass : ∑ v ∈ range (K+1), y v=n*m) (i : Fin m) :
    (deal K y i).card = n := by
  simp only [deal,countMultiset,Multiset.card_sum,Multiset.card_replicate,rank_sum,last y mass]

lemma weighted (y : ℕ → ℕ) (i : Fin m) (k : ℕ) :
    (∑ v ∈ range k, v*quota y i v)+(∑ v ∈ range k, atRank y i (v+1)) =
      k*atRank y i k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    have e := congrArg (fun t => k*t) (rank_step y i k)
    nlinarith only [e,ih]

lemma row_load (y : ℕ → ℕ) (mass : ∑ v ∈ range (K+1), y v=n*m) (i : Fin m) :
    (deal K y i).sum + ∑ v ∈ range K, atRank y i (v+1) = K*n := by
  have e := weighted y i (K+1)
  rw [sum_range_succ (fun v => atRank y i (v+1)),last y mass,Nat.succ_mul] at e
  have w : (deal K y i).sum = ∑ v ∈ range (K+1), v*quota y i v := by
    simp only [deal,countMultiset,Multiset.sum_sum,Multiset.sum_replicate,smul_eq_mul]
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [w];omega

lemma spread (y : ℕ → ℕ) (mass : ∑ v ∈ range (K+1), y v=n*m) (i j : Fin m) :
    (deal K y i).sum ≤ (deal K y j).sum+K := by
  have pm : 0<m := by have := i.isLt;omega
  have rank (a : ℕ) : (a+j.val)/m ≤ (a+i.val)/m+1 := by
    rw [← Nat.add_div_right _ pm]
    have := j.isLt
    exact Nat.div_le_div_right (by omega)
  have bound (v) (_ : v ∈ range K) : atRank y j (v+1) ≤ atRank y i (v+1)+1 := rank _
  have le := sum_le_sum bound
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at le
  have := row_load y mass i
  have := row_load y mass j
  omega

lemma split_point (k m : ℕ) (y : ℕ → ℕ) (down : ∀ i, i+1<k → y (i+1)≤y i) :
    ∃ t≤k, (∀ i, i<t → m≤y i) ∧ (∀ i, t≤i → i<k → y i≤m) := by
  induction k with
  | zero => exact ⟨0,le_rfl,by intros;omega,by intros;omega⟩
  | succ k ih =>
    by_cases big : m≤y k
    · refine ⟨k+1,le_rfl,?_,by intros;omega⟩
      intro i hi
      have d (j) (ij : i≤j) (jk : j≤k) : y j≤y i := by
        induction j,ij using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ h => exact (down j (by omega)).trans (h (by omega))
      exact big.trans (d k (by omega) le_rfl)
    · obtain ⟨t,tk,low,high⟩ := ih fun i h => down i (by omega)
      refine ⟨t,by omega,low,?_⟩
      intro i ti ik
      by_cases eq : i=k
      · subst i;omega
      exact high i ti (by omega)

lemma truncate_sum {k : ℕ} (y : ℕ → ℕ) (tk : t ≤ k)
    (low : ∀ i, i<t → m≤y i) (high : ∀ i, t≤i → i<k → y i≤m) :
    (∑ i ∈ range k, min m (y i)) + (∑ i ∈ range t, y i) =
      t*m + (∑ i ∈ range k, y i) := by
  have a : (∑ i ∈ range t, min m (y i)) = t*m := by
    calc
      _ = ∑ _i ∈ range t, m := sum_congr rfl fun i hi => min_eq_left (low i (mem_range.mp hi))
      _ = _ := by simp
  have b : (∑ i ∈ range (k-t), min m (y (t+i))) = ∑ i ∈ range (k-t), y (t+i) := by
    apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    exact min_eq_right (high _ (by omega) (by omega))
  rw [show k=t+(k-t) by omega,sum_range_add,sum_range_add y,a,b]
  omega

lemma quota_cut (y : ℕ → ℕ) (i : Fin m) (v : ℕ) :
    (m≤y v → 1≤quota y i v) ∧ (y v≤m → quota y i v≤1) := by
  have pm : 0<m := by have := i.isLt;omega
  have e := rank_step y i v
  have r : atRank y i v + 1 = ((∑ a ∈ range v, y a)+i.val+m)/m :=
    (Nat.add_div_right _ pm).symm
  have w : atRank y i (v+1) = ((∑ a ∈ range v, y a)+y v+i.val)/m := by
    unfold atRank;rw [sum_range_succ]
  constructor
  · intro small
    have le : atRank y i v + 1 ≤ atRank y i (v+1) := by
      rw [r,w];exact Nat.div_le_div_right (by omega)
    omega
  · intro large
    have le : atRank y i (v+1)≤atRank y i v+1 := by
      rw [r,w];exact Nat.div_le_div_right (by omega)
    omega
end DenseRows
end


-- begin DenseRange
section
/-!
A condition on the inventory truncated at m. It permits a support
larger than the block size. Liuning Peng with OpenAI Codex.
-/
namespace DenseRows
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {K m n c h r L : ℕ}

lemma count_holes (K : ℕ) (z : ℕ → ℕ) :
    holes K (countMultiset K z)+(∑ i ∈ range (K+1), min 1 (z i))=K+1 := by
  have hit (i : ℕ) (ik : i ∈ range (K+1)) : i ∈ countMultiset K z ↔ 0<z i := by
    constructor
    · intro hi
      obtain ⟨v,_,hv⟩ := Multiset.mem_sum.mp hi
      obtain ⟨ne,rfl⟩ := Multiset.mem_replicate.mp hv
      omega
    · intro hi
      exact Multiset.mem_sum.mpr ⟨i,ik,Multiset.mem_replicate.mpr ⟨by omega,rfl⟩⟩
  have eq : (∑ i ∈ range (K+1), min 1 (z i)) =
      ((range (K+1)).filter (· ∈ countMultiset K z)).card := by
    have c : ((range (K+1)).filter (· ∈ countMultiset K z)).card =
        ∑ i ∈ range (K+1), if i ∈ countMultiset K z then 1 else 0 := by
      rw [← sum_filter];simp
    rw [c]
    apply sum_congr rfl;intro i hi
    by_cases mem : i ∈ countMultiset K z
    · rw [if_pos mem,min_eq_left ((hit i hi).mp mem)]
    · have z0 : z i=0 := Nat.eq_zero_of_not_pos (fun p => mem ((hit i hi).mpr p))
      simp [mem,z0]
  rw [eq,add_comm,holes,card_filter_add_card_filter_not,card_range]

lemma deal_holes (_hm : 1≤m) (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (dense : (K+1)*m ≤ h*m + ∑ i ∈ range (K+1), min m (y i)) (i : Fin m) :
    holes K (deal K y i) ≤ h := by
  obtain ⟨t,tk,lo,hi⟩ := split_point (K+1) m y (fun j hj => hy j (by omega))
  have base := truncate_sum y tk lo hi
  rw [mass] at base
  have at_one := truncate_sum (m:=1) (quota y i) tk
    (fun j jt => (quota_cut y i j).1 (lo _ jt))
    (fun j tj jk => (quota_cut y i j).2 (hi _ tj jk))
  rw [rank_sum,rank_sum,last y mass,mul_one] at at_one
  have div : atRank y i t*m ≤ (∑ v ∈ range t, y v)+i.val := Nat.div_mul_le_self _ _
  have bound : (atRank y i t + (K+1))*m < (t+n+h+1)*m := by
    rw [Nat.add_mul (atRank y i t) (K+1),Nat.add_mul (t+n+h) 1,
      Nat.add_mul (t+n) h,Nat.add_mul t n,one_mul]
    have := i.isLt
    omega
  have le := Nat.lt_of_mul_lt_mul_right bound
  have eq := count_holes K (quota y i)
  unfold deal;omega

/-- Sufficient for the exact original conclusion. There is no scaling of
the multiplicities. Every correcting transfer is between two actual rows. -/
theorem dense (hm : 1≤m) (step : K≤r*L) (space : 2*h+3*r+L ≤ K+2)
    (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m) (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (cover : (K+1)*m ≤ h*m + ∑ i ∈ range (K+1), min m (y i)) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let F : Fin m → Bag := deal K y
  have all : ∑ i, F i = countMultiset K y := inventory hm K y
  have total : (∑ i, F i).sum = c*m := by
    rw [all,countMultiset,Multiset.sum_sum,← wt]
    simp only [Multiset.sum_replicate,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have mean : ∑ i, (F i).sum = ∑ _i : Fin m, c := by
    rw [← Multiset.sum_sum,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  have ok (i : Fin m) : Close n c K h (F i) := by
    refine ⟨row_size y mass i,?_,?_,deal_holes hm y hy mass cover i⟩
    · by_contra! bad
      have lt (j : Fin m) (_ : j ∈ univ) : (F j).sum < c :=
        lt_of_le_of_lt (spread y mass j i) bad
      exact (ne_of_lt (sum_lt_sum (fun j hj => (lt j hj).le) ⟨i,mem_univ _,lt i (mem_univ _)⟩)) mean
    · by_contra! bad
      have gt (j : Fin m) (_ : j ∈ univ) : c < (F j).sum := by
        have le : (F i).sum ≤ (F j).sum + K := spread y mass i j
        omega
      exact (ne_of_lt (sum_lt_sum (fun j hj => (gt j hj).le) ⟨i,mem_univ _,gt i (mem_univ _)⟩)) mean.symm
  obtain ⟨G,g,eq⟩ := equalize hm step space F ok total
  rw [all] at eq
  refine ⟨G,fun i => ⟨(g i).1,?_,(g i).2⟩,eq⟩
  intro v hv
  have mem : v ∈ countMultiset K y := by rw [← eq];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
  obtain ⟨w,hw,hwv⟩ := Multiset.mem_sum.mp mem
  have := mem_range.mp hw
  have := (Multiset.mem_replicate.mp hwv).2
  omega

/-- For multiplicities at most m a convenient numerical form avoids a
truncated sum. -/
theorem low_multiplicity (hm : 1≤m) (step : K≤r*L)
    (space : 2*(K+1-n)+3*r+L ≤ K+2)
    (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤ y i) (cap : y 0≤m)
    (mass : ∑ i ∈ range (K+1), y i=n*m) (wt : ∑ i ∈ range (K+1), i*y i=c*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  have le (i : ℕ) (hi : i≤K) : y i≤m := by
    induction i with
    | zero => exact cap
    | succ i ih => exact (hy i (by omega)).trans (ih (by omega))
  have eq : (∑ i ∈ range (K+1), min m (y i)) = n*m :=
    (sum_congr rfl (fun i hi => min_eq_right (le i (by have := mem_range.mp hi;omega)))).trans mass
  apply dense hm step space y hy mass wt
  rw [eq,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
end DenseRows
end


-- begin DenseCheck
section
#print axioms DenseRows.matched
#print axioms DenseRows.transfer
#print axioms DenseRows.chain
#print axioms DenseRows.equalize
#print axioms DenseRows.rotated
#print axioms DenseRows.spread
#print axioms DenseRows.deal_holes
#print axioms DenseRows.dense
#print axioms DenseRows.low_multiplicity
end


import Fill
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat

-- begin ReservePair
section
/-!
A reserve of m copies of each of two values with difference d can
decrease a spread s+d to s whenever 1 ≤ d ≤ s. The spread is the
difference of the largest and smallest row sums. No mean is prescribed.

Liuning Peng with OpenAI Codex. The use of adjacent pairs for the
integer problem comes from @Alex-Bouchet's reduction R2. Here the two
values may be farther apart, and we control pairwise differences.
-/
namespace Reserves
open Finset
abbrev Bag := Multiset ℕ
variable {s d m : ℕ}

def Spread (s : ℕ) (f : Fin m → ℕ) := ∀ i j, f i ≤ f j+s

lemma change (F G : Fin m → ℕ) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → G k = F k) :
    (∑ k, G k) + F i + F j = (∑ k, F k) + G i + G j := by
  have term (k : Fin m) :
      G k + (if k=i then F i else 0) + (if k=j then F j else 0) =
      F k + (if k=i then G i else 0) + (if k=j then G j else 0) := by
    by_cases ki : k=i
    · subst k;simp [ne, add_comm]
    by_cases kj : k=j
    · subst k;simp [ne.symm, add_comm]
    simp [ki,kj,same k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁:=univ) rfl fun k _ => term k

/-- Assign two items to each row so that no transfer of a large item
can improve the sum of squares. -/
private lemma stationary (f : Fin m → ℕ) (pd : 1 ≤ d) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧
      ∀ i j, 1 ≤ k i → k j ≤ 1 → f i + d*k i ≤ f j + d*k j+d := by
  classical
  let energy (k : Fin m → ℕ) := ∑ i, (f i + d*k i)^2
  let H := fun z => ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧ energy k=z
  have ex : ∃ z, H z := ⟨_,fun _ => 1, fun _ => by exact (by decide : (1:ℕ) ≤ 2),by simp,rfl⟩
  obtain ⟨k,hk,mass,best⟩ := Nat.find_spec ex
  refine ⟨k,hk,mass,?_⟩
  intro i j pi sj
  by_contra! bad
  have ne : i ≠ j := by intro e; subst i;omega
  let r := fun l => if l=i then k l-1 else if l=j then k l+1 else k l
  have hi : r i+1=k i := by simp [r];omega
  have hj : r j=k j+1 := by simp [r,ne.symm]
  have same (l) (li : l ≠ i) (lj : l ≠ j) : r l = k l := by simp [r,li,lj]
  have ok (l) : r l ≤ 2 := by
    by_cases li : l=i
    · subst l;have := hk i;omega
    by_cases lj : l=j
    · subst l;omega
    rw [same l li lj];exact hk l
  have card : ∑ l, r l=m := by have := change k r i j ne same;omega
  have lb : energy k ≤ energy r := by
    rw [best];exact Nat.find_min' ex ⟨r,ok,card,rfl⟩
  have t := change (fun l => (f l + d*k l)^2) (fun l => (f l + d*r l)^2)
    i j ne (fun l li lj => by rw [same l li lj])
  unfold energy at lb
  have step : (f i + d*k i)^2 + (f j + d*k j)^2 ≤
      (f i + d*r i)^2 + (f j + d*r j)^2 := by omega
  rw [← hi,Nat.mul_succ] at step bad
  rw [hj,Nat.mul_succ d (k j)] at step
  have gain := Nat.mul_lt_mul_of_pos_left bad (show 0 < d from pd)
  nlinarith only [step,gain]

private lemma ends (k : Fin m → ℕ) (hk : ∀ i, k i ≤ 2) (mass : ∑ i, k i=m) :
    (∀ i, k i=0 → ∃ j, k j=2) ∧ (∀ i, k i=2 → ∃ j, k j=0) := by
  constructor
  · intro i z
    by_contra! missing
    have small (l : Fin m) (_ : l ∈ univ) : k l ≤ 1 := by
      have := hk l;have := missing l;omega
    have h := sum_lt_sum small ⟨i,mem_univ _,by omega⟩
    simp [mass] at h
  · intro i z
    by_contra! missing
    have large (l : Fin m) (_ : l ∈ univ) : 1 ≤ k l := by
      have := missing l;omega
    have h := sum_lt_sum large ⟨i,mem_univ _,by omega⟩
    simp [mass] at h

theorem allocate (f : Fin m → ℕ) (pd : 1 ≤ d) (ds : d ≤ s) (le : Spread (s+d) f) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧ Spread s (fun i => f i+d*k i) := by
  obtain ⟨k,hk,mass,stable⟩ := stationary f pd
  obtain ⟨hi,lo⟩ := ends k hk mass
  refine ⟨k,hk,mass,?_⟩
  intro i j
  change f i + d*k i ≤ f j + d*k j+s
  have ij := le i j
  have ci := hk i
  have cj := hk j
  by_cases low : k i=0
  · by_cases no : k j=0
    · obtain ⟨l,el⟩ := hi i low
      have st := stable l j (by omega) (by omega)
      have := le i l
      rw [el,no,mul_zero,mul_two] at st
      rw [low,no,mul_zero];omega
    · have bd := Nat.mul_le_mul_left d (show 1 ≤ k j by omega)
      rw [mul_one] at bd
      rw [low,mul_zero];omega
  by_cases high : k j=2
  · by_cases top : k i=2
    · obtain ⟨l,el⟩ := lo j high
      have st := stable i l (by omega) (by omega)
      have := le l j
      rw [top,el,mul_zero,mul_two] at st
      rw [top,high,mul_two];omega
    · have bd := Nat.mul_le_mul_left d (show k i ≤ 1 by omega)
      rw [mul_one] at bd
      rw [high,mul_two];omega
  have := stable i j (by omega) (by omega)
  omega

/-- Adding exactly m copies of A shrinks an arbitrary spread t to s.
The entries of A may be redistributed freely between the m rows. -/
def Adjust (m : ℕ) (A : Bag) (s t : ℕ) : Prop :=
  ∀ n : ℕ, ∀ F : Fin m → Bag, (∀ i, (F i).card=n) → Spread t (fun i => (F i).sum) →
    ∃ G : Fin m → Bag, (∀ i, (G i).card=n+A.card) ∧
      ∑ i, G i=(∑ i, F i)+m • A ∧ Spread s (fun i => (G i).sum)

variable {t u r : ℕ} {A B : Bag}

lemma Adjust.keep (m : ℕ) (A : Bag) (s : ℕ) : Adjust m A s s := by
  intro n F sz sp
  refine ⟨fun i => F i + A,fun i => by rw [Multiset.card_add,sz],?_,?_⟩
  · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
  · intro i j
    change (F i + A).sum ≤ (F j+A).sum+s
    rw [Multiset.sum_add,Multiset.sum_add]
    have := sp i j;dsimp only at this;omega

lemma Adjust.down (h : Adjust m A s t) (rt : r ≤ t) : Adjust m A s r := by
  intro n F sz sp
  apply h n F sz
  intro i j;have := sp i j;omega

lemma Adjust.join (a : Adjust m A s t) (b : Adjust m B t u) : Adjust m (A+B) s u := by
  intro n F sz sp
  obtain ⟨G,cg,eg,dg⟩ := b n F sz sp
  obtain ⟨H,ch,eh,dh⟩ := a _ G cg dg
  refine ⟨H,fun i => by rw [ch,Multiset.card_add];omega,?_,dh⟩
  rw [eh,eg,nsmul_add];ac_rfl

lemma Adjust.pair (m a : ℕ) (pd : 1 ≤ d) (ds : d ≤ s) :
    Adjust m ({a} + {a+d}) s (s+d) := by
  intro n F sz sp
  obtain ⟨k,hk,total,small⟩ := allocate (fun i => (F i).sum) pd ds sp
  let l := fun i => 2-k i
  have cnt (i) : l i + k i = 2 := Nat.sub_add_cancel (hk i)
  have tl : ∑ i, l i=m := by
    have eq := sum_congr (s₁:=univ) rfl fun i _ => cnt i
    rw [sum_add_distrib,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    omega
  let G := fun i => F i + Multiset.replicate (l i) a + Multiset.replicate (k i) (a+d)
  refine ⟨G,?_,?_,?_⟩
  · intro i
    simp only [G,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,sz]
    have := cnt i;omega
  · unfold G
    rw [sum_add_distrib,sum_add_distrib,Fill.pool,Fill.pool,tl,total,nsmul_add,
      Multiset.nsmul_singleton,Multiset.nsmul_singleton,add_assoc]
  · have val (i) : (G i).sum = (F i).sum + d*k i + 2*a := by
      simp only [G,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul]
      nlinarith only [congrArg (fun r => r*a) (cnt i)]
    intro i j;change (G i).sum ≤ (G j).sum+s
    rw [val,val]
    have := small i j;dsimp only at this;omega
end Reserves
end


-- begin ReserveChunks
section
/-!
A sorted batch of m entries is assigned to m rows in opposite order of
current sums. The whole construction keeps a bound on the spread in every
intermediate partition. Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset
variable {m w t : ℕ} {A X : Bag}

def column (z : Fin m → ℕ) : Bag := ∑ i, ({z i} : Bag)

private lemma list_column (l : List ℕ) : column l.get = ↑l := by
  have h := Multiset.sum_map_singleton (l : Bag)
  rw [Multiset.map_coe,Multiset.sum_coe,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn] at h
  simpa [column,List.ofFn_get,Function.comp_def] using h

private lemma index_column (len : A.card=m) : ∃ z : Fin m → ℕ, column z=A := by
  have l : A.toList.length=m := by simpa using len
  clear len
  subst m
  exact ⟨_,(list_column A.toList).trans (Multiset.coe_toList _)⟩

lemma assign (len : A.card=m) (small : ∀ a ∈ A, ∀ b ∈ A, a ≤ b+w)
    (f : Fin m → ℕ) (sp : Spread w f) :
    ∃ z : Fin m → ℕ, column z=A ∧ Spread w (fun i => f i+z i) := by
  classical
  let H (x) := ∃ z : Fin m → ℕ, column z=A ∧ ∑ i, f i*z i=x
  have ex : ∃ x, H x := by
    obtain ⟨z,hz⟩ := index_column len
    exact ⟨_,z,hz,rfl⟩
  obtain ⟨z,hz,ez⟩ := Nat.find_spec ex
  have mem (i) : z i ∈ A := by
    rw [← hz];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,by simp⟩
  refine ⟨z,hz,?_⟩
  intro i j
  have s := sp i j
  have r := small _ (mem i) _ (mem j)
  by_contra! bad
  have fi : f j < f i := by omega
  have zi : z j < z i := by omega
  have ne : i≠j := by intro e;subst i;omega
  let x := fun k => if k=i then z j else if k=j then z i else z k
  have xi : x i=z j := by simp [x]
  have xj : x j=z i := by simp [x,ne.symm]
  have same (k) (ki : k≠i) (kj : k≠j) : x k=z k := by simp [x,ki,kj]
  have col : column x=A := by
    rw [← hz]
    let S := (univ.erase i).erase j
    have st : ∑ k ∈ S, ({x k} : Bag) = ∑ k ∈ S, ({z k} : Bag) := by
      apply sum_congr rfl
      intro k hk
      rw [same _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    have split (a : Fin m → ℕ) :
        column a = ({a i} : Bag)+({a j}+∑ k ∈ S, ({a k} : Bag)) := by
      unfold S
      rw [add_sum_erase _ (fun k => ({a k} : Bag)) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),add_sum_erase _ (fun k => ({a k} : Bag)) (mem_univ i)]
      rfl
    rw [split x,split z,xi,xj,st];ac_rfl
  have best := Nat.find_min' ex (m:=∑ k, f k*x k) ⟨x,col,rfl⟩
  have e := change (fun k => f k*z k) (fun k => f k*x k) i j ne
    (fun k ki kj => by rw [same k ki kj])
  rw [xi,xj,ez] at e
  have strict : f j*z i + f i*z j < f i*z i + f j*z j := by
    have a := Nat.mul_lt_mul_of_pos_right fi (show 0 < z i-z j by omega)
    have b : z i-z j+z j=z i := by omega
    nlinarith only [a,congrArg (fun t => f i*t) b,congrArg (fun t => f j*t) b]
  omega

def Window (m w : ℕ) (X : Bag) :=
  ∀ a ∈ X, ∀ b ∈ X, a+w<b → m < (X.filter (fun i => a<i ∧ i<b)).card

private lemma misses (U : Bag) {a b : ℕ} (none : ∀ i ∈ U, ¬(a<i ∧ i<b)) :
    U.filter (fun i => a<i ∧ i<b) = 0 := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons i U ih =>
    have ni := none i (by simp)
    have h := ih (fun j hj => none j (by simp [hj]))
    rw [Multiset.filter_cons,if_neg ni,h,zero_add]

/-- Removing the m least entries gives one bounded column and leaves
the same condition available for all further batches. -/
lemma peel (size : m ≤ X.card) (win : Window m w X) :
    ∃ U V : Bag, X=U+V ∧ U.card=m ∧ (∀ a ∈ U, ∀ b ∈ U, a≤b+w) ∧ Window m w V := by
  let l := X.sort (· ≤ ·)
  let U := (↑(l.take m) : Bag)
  let V := (↑(l.drop m) : Bag)
  have e : X=U+V := by
    unfold U V;rw [Multiset.coe_add,List.take_append_drop];exact (Multiset.sort_eq _ _).symm
  have les : ∀ i ∈ U, ∀ j ∈ V, i ≤ j := by
    have p : (l.take m ++ l.drop m).Pairwise (· ≤ ·) := by
      rw [List.take_append_drop]; exact Multiset.pairwise_sort _ _
    exact (List.pairwise_append.mp p).2.2
  have nc : U.card=m := by simp [U,l,List.length_take,min_eq_left size]
  refine ⟨U,V,e,nc,?_,?_⟩
  · intro a ha b hb
    by_contra! bad
    have h := win b (by rw [e];simp [hb]) a (by rw [e];simp [ha]) bad
    have z := misses (a:=b) (b:=a) V fun i hi => by have := les a ha i hi;omega
    rw [e,Multiset.filter_add,z,add_zero,← nc] at h
    exact (not_le_of_gt h) (Multiset.card_le_card (Multiset.filter_le _ _))
  · intro a ha b hb bad
    have h := win a (by rw [e];simp [ha]) b (by rw [e];simp [hb]) bad
    have z := misses (a:=a) (b:=b) U fun i hi => by have := les i hi a ha;omega
    rwa [e,Multiset.filter_add,z,zero_add] at h

theorem chunks (len : X.card = t*m) (win : Window m w X) :
    ∃ F : Fin m → Bag, (∀ i, (F i).card=t) ∧ ∑ i, F i=X ∧ Spread w (fun i => (F i).sum) := by
  induction t generalizing X with
  | zero =>
    have e := Multiset.card_eq_zero.mp (show X.card=0 by simpa using len)
    exact ⟨fun _ => 0,by simp,by simp [e],by intro i j; simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨U,V,e,nu,diam,rest⟩ := peel (by omega) win
    rw [e,Multiset.card_add] at len
    obtain ⟨F,nf,ef,sf⟩ := ih (by omega) rest
    obtain ⟨z,ez,sz⟩ := assign nu diam _ sf
    refine ⟨fun i => F i+{z i},fun i => by simp [nf],?_,?_⟩
    · unfold column at ez
      rw [sum_add_distrib,ef,ez,add_comm,e]
    · intro i j
      change (F i+{z i}).sum ≤ (F j+{z j}).sum + w
      rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]
      exact sz i j

end Reserves
end


-- begin ReserveLayers
section
/-!
Full batches of labels in a decreasing inventory.
Liuning Peng with OpenAI Codex. Group four successive labels into
two disjoint pairs of difference two. One adjacent pair suffices to
start the construction, at a loss of at most one unit of capacity.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m s k u v : ℕ} {A B : Bag}

structure Grow (m : ℕ) (A : Bag) (u : ℕ) : Prop where
  wide : ∀ s, 2 ≤ s → Adjust m A s (s+u)
  start : 1 ≤ u → Adjust m A 1 (max 2 u)

lemma Grow.zero (m : ℕ) (A : Bag) : Grow m A 0 :=
  ⟨fun s _ => Adjust.keep m A s,by omega⟩

lemma Grow.join (a : Grow m A u) (b : Grow m B v) : Grow m (A+B) (u+v) := by
  constructor
  · intro s hs
    rw [← add_assoc]
    exact (a.wide s hs).join (b.wide _ (by omega))
  · intro hv
    by_cases pos : 1 ≤ u
    · exact ((a.start pos).join (b.wide _ (by omega))).down (by omega)
    · rw [add_comm A B]
      exact ((b.start (by omega)).join (a.wide _ (by omega))).down (by omega)

lemma Grow.copies (a : Grow m A u) (t : ℕ) : Grow m (t • A) (t*u) := by
  induction t with
  | zero => rw [zero_mul];exact Grow.zero _ _
  | succ t ih => rw [succ_nsmul,Nat.succ_mul];exact ih.join a

def run (k : ℕ) : Bag := ∑ i ∈ range (k+1), ({i} : Bag)

lemma four (m x : ℕ) (hs : 2 ≤ s) :
    Adjust m (({x} : Bag)+{x+1}+{x+2}+{x+3}) s (s+4) := by
  have z := (Adjust.pair (s:=s) (d:=2) m x (by omega) hs).join
    (Adjust.pair (s:=s+2) (d:=2) m (x+1) (by omega) (by omega))
  rw [show x+1+2=x+3 by omega] at z
  rw [show ({x} : Bag)+{x+1}+{x+2}+{x+3}=({x}+{x+2})+({x+1}+{x+3}) by ac_rfl]
  exact z

lemma extend_four (h : Grow m A u) (pu : 1 ≤ u) (x : ℕ) :
    Grow m (A+(({x} : Bag)+{x+1}+{x+2}+{x+3})) (u+4) := by
  constructor
  · intro s hs
    rw [← Nat.add_assoc]
    exact (h.wide s hs).join (four m x (by omega))
  · intro _
    exact ((h.start pu).join (four m x (by omega))).down (by omega)

lemma run_grow (m k : ℕ) : Grow m (run k) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases big : 5≤k
    · let u := k-4
      have eq : k=u+4 := by unfold u;omega
      have e : run k = run u + (({u+1} : Bag)+{u+1+1}+{u+1+2}+{u+1+3}) := by
        unfold run
        rw [eq,show u+4+1=u+1+1+1+1+1 by omega,
          sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
        rw [show u+1+2=u+1+1+1 by omega,show u+1+3=u+1+1+1+1 by omega]
        simp only [add_assoc]
      rw [e,eq]
      exact extend_four (ih u (by omega)) (by omega) (u+1)
    have first (s) (ps : 1 ≤ s) : Adjust m (({0} : Bag)+{1}) s (s+1) :=
      Adjust.pair m 0 le_rfl ps
    have tiny : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases tiny with rfl|rfl|rfl|rfl|rfl
    · exact Grow.zero m _
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      exact ⟨fun s _ => first s (by omega),fun _ => first 1 le_rfl⟩
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs
        rw [show ({0} : Bag)+{1}+{2}=({0}+{2})+{1} by ac_rfl]
        exact (Adjust.pair (d:=2) m 0 (by omega) hs).join (Adjust.keep m {1} _)
      · intro _
        exact (first 1 le_rfl).join (Adjust.keep m {2} _)
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs; exact (four m 0 hs).down (by omega)
      · intro _
        rw [add_assoc (({0} : Bag)+{1})]
        exact (first 1 le_rfl).join (Adjust.pair (d:=1) m 2 le_rfl (by omega))
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs
        exact (four m 0 hs).join (Adjust.keep m {4} _)
      · intro _
        rw [show ({0} : Bag)+{1}+{2}+{3}+{4}=(({0}+{1})+({2}+{4}))+{3} by ac_rfl]
        exact ((first 1 le_rfl).join (Adjust.pair (d:=2) m 2 (by omega) le_rfl)).join
          (Adjust.keep m {3} _)

lemma multiset_card (k : ℕ) (q : ℕ → ℕ) :
    (countMultiset k q).card = ∑ i ∈ range (k+1), q i := by
  simp only [countMultiset,Multiset.card_sum,Multiset.card_replicate]

lemma scale_sum (t : ℕ) (S : Finset ℕ) (f : ℕ → Bag) :
    t • (∑ i ∈ S, f i) = ∑ i ∈ S, t • f i := by
  induction t with
  | zero => simp
  | succ t ih => simp only [succ_nsmul,ih,sum_add_distrib]

lemma runs (m k : ℕ) (q : ℕ → ℕ) (dec : ∀ i, i<k → q (i+1) ≤ q i) :
    Grow m (countMultiset k q) ((countMultiset k q).card - q 0) := by
  induction k generalizing q with
  | zero =>
    rw [multiset_card,sum_range_succ,sum_range_zero,zero_add,Nat.sub_self]
    exact Grow.zero _ _
  | succ k ih =>
    let t := q (k+1)
    let f := fun i => q i - t
    have down (i) (hi : i<k) : f (i+1) ≤ f i := Nat.sub_le_sub_right (dec i (by omega)) _
    have bottom (i) (hi : i ≤ k+1) : t ≤ q i := by
      have d (j) (ij : i≤j) (jk : j≤k+1) : q j ≤ q i := by
        induction j, ij using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ hj => exact (dec j (by omega)).trans (hj (by omega))
      exact d _ hi le_rfl
    have e : countMultiset (k+1) q = countMultiset k f + t • run (k+1) := by
      unfold countMultiset run
      rw [sum_range_succ,sum_range_succ (fun i => ({i} : Bag)),nsmul_add,
        Multiset.nsmul_singleton,← add_assoc]
      congr 1
      rw [scale_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [Multiset.nsmul_singleton,← Multiset.replicate_add]
      unfold f;rw [Nat.sub_add_cancel (bottom i (by have := mem_range.mp hi;omega))]
    have lc : f 0 ≤ (countMultiset k f).card := by
      rw [multiset_card]
      exact single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have z : (t • run (k+1)).card = t*(k+1)+t := by
      rw [Multiset.card_nsmul]
      simp only [run,Multiset.card_sum,Multiset.card_singleton,sum_const,card_range,
        smul_eq_mul,mul_one]
      ring
    have a := bottom 0 (by omega)
    have c : f 0+t=q 0 := Nat.sub_add_cancel a
    rw [e,Multiset.card_add,z,show (countMultiset k f).card+(t*(k+1)+t)-q 0 =
        (countMultiset k f).card-f 0+t*(k+1) by omega]
    exact (ih f down).join ((run_grow m (k+1)).copies t)
end Reserves
end


-- begin ReserveRemainder
section
/-!
The histogram of remainders has fewer than m copies at each label.
If it fills t columns of m entries, each sorted column has span at
most K+2−t. Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m t K n c : ℕ}

lemma member {y : ℕ → ℕ} {v : ℕ} (mem : v ∈ countMultiset K y) : v ≤ K := by
  obtain ⟨w,hw,eq⟩ := Multiset.mem_sum.mp mem
  have := mem_range.mp hw
  have := (Multiset.mem_replicate.mp eq).2
  omega

private lemma filter_card (K : ℕ) (r : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((countMultiset K r).filter p).card = ∑ i ∈ (range (K+1)).filter p, r i := by
  let h : Bag →+ Bag := {
    toFun := Multiset.filter p
    map_zero' := by simp
    map_add' := fun _ _ => Multiset.filter_add _ _ _ }
  change (h (countMultiset K r)).card = _
  rw [countMultiset,map_sum,Multiset.card_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (r i) i).filter p).card = _
  by_cases pi : p i
  · rw [Multiset.filter_eq_self.mpr (by
      intro x hx;rw [(Multiset.mem_replicate.mp hx).2];exact pi),if_pos pi,Multiset.card_replicate]
  · rw [if_neg pi]
    induction r i with
    | zero => simp
    | succ j ih => rw [Multiset.replicate_succ,Multiset.filter_cons,if_neg pi];exact ih

lemma remainder_window (r : ℕ → ℕ) (small : ∀ i, r i<m)
    (total : (countMultiset K r).card=t*m) :
    Window m (K+2-t) (countMultiset K r) := by
  intro a ha b hb gap
  have bk := member hb
  let p (i : ℕ) := a<i ∧ i<b
  let S := (range (K+1)).filter (fun i => ¬p i)
  have mid : (range (K+1)).filter p = Ico (a+1) b := by
    ext i;rw [mem_filter,mem_range,mem_Ico];unfold p;omega
  have num : b-a-1 + S.card = K+1 := by
    have e := card_filter_add_card_filter_not (s:=range (K+1)) p
    rw [mid,Nat.card_Ico,card_range] at e
    change b-(a+1) + S.card = _ at e
    omega
  have lt : ∑ i ∈ S, r i < S.card*m := by
    have mem : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold p;omega⟩
    have h := sum_lt_sum (s:=S) (f:=r) (g:=fun _ => m) (fun i _ => (small i).le)
      ⟨0,mem,small 0⟩
    rwa [sum_const,smul_eq_mul] at h
  have enough := Nat.mul_le_mul_right m (show S.card+1 ≤ t by omega)
  rw [Nat.succ_mul] at enough
  have split : (∑ i ∈ (range (K+1)).filter p, r i) + (∑ i ∈ S, r i) = t*m := by
    unfold S
    rw [sum_filter_add_sum_filter_not,← multiset_card,total]
  change m < ((countMultiset K r).filter p).card
  rw [filter_card];omega

lemma distribute_batches (m K : ℕ) (y : ℕ → ℕ) :
    let q i := y i / m
    let r i := y i % m
    countMultiset K y = countMultiset K r + m • countMultiset K q := by
  intro q r
  unfold countMultiset
  rw [scale_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Multiset.nsmul_replicate,← Multiset.replicate_add]
  unfold r q
  rw [add_comm,Nat.div_add_mod]

lemma exact_of_spread (F : Fin m → Bag) (sp : Spread 1 (fun i => (F i).sum))
    (wt : ∑ i, (F i).sum = c*m) : ∀ i, (F i).sum=c := by
  have mean : ∑ i, (F i).sum = ∑ _i : Fin m, c := by
    rw [wt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  intro i
  by_contra ne
  rcases lt_or_gt_of_ne ne with lo|hi
  · have h (j : Fin m) (_ : j ∈ univ) : (F j).sum≤c := by have := sp j i;dsimp only at this;omega
    exact (ne_of_lt (sum_lt_sum h ⟨i,mem_univ _,lo⟩)) mean
  · have h (j : Fin m) (_ : j ∈ univ) : c≤(F j).sum := by have := sp i j;dsimp only at this;omega
    exact (ne_of_lt (sum_lt_sum h ⟨i,mem_univ _,hi⟩)) mean.symm

/-- The reserve only needs a small number of full constant-zero rows.
Equivalently at least K+2 slots per row remain after removing all complete
batches of zeros. -/
theorem available (hm : 1 ≤ m) (y : ℕ → ℕ)
    (down : ∀ v, v<K → y (v+1) ≤ y v)
    (mass : ∑ v ∈ range (K+1), y v=n*m)
    (wt : ∑ v ∈ range (K+1), v*y v=c*m)
    (room : y 0/m + K + 2 ≤ n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let q i := y i / m
  let r i := y i % m
  let A := countMultiset K q
  let X := countMultiset K r
  have split : countMultiset K y = X + m • A := distribute_batches m K y
  have size := (multiset_card K y).trans mass
  rw [split,Multiset.card_add,Multiset.card_nsmul,mul_comm m] at size
  have le : A.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hm;omega
  let t := n - A.card
  have tx : t + A.card=n := Nat.sub_add_cancel le
  have len : X.card=t*m := by
    have s : t*m+A.card*m=n*m := by rw [← Nat.add_mul,tx]
    omega
  have win := remainder_window r (fun i => Nat.mod_lt _ hm) len
  obtain ⟨F,cf,ef,sf⟩ := chunks len win
  have sorted (i) (hi : i<K) : q (i+1)≤q i := Nat.div_le_div_right (down i hi)
  have grow : Grow m A (A.card-q 0) := runs m _ _ sorted
  change q 0 + K + 2 ≤ n at room
  have lift : Adjust m A 1 (K+2-t) := by
    by_cases ok : 1 ≤ A.card-q 0
    · exact (grow.start ok).down (by omega)
    · exact (Adjust.keep _ _ _).down (by omega)
  obtain ⟨G,cg,eg,sg⟩ := lift t F cf sf
  rw [ef,← split] at eg
  have total : ∑ i, (G i).sum = c*m := by
    rw [← Multiset.sum_sum,eg,countMultiset,Multiset.sum_sum]
    simp only [Multiset.sum_replicate,smul_eq_mul]
    rw [← wt]
    apply sum_congr rfl;intro v _;exact mul_comm _ _
  have exactSum := exact_of_spread G sg total
  refine ⟨G,fun i => ⟨(cg i).trans tx,?_,exactSum i⟩,eg⟩
  intro v hv
  apply member (y:=y)
  rw [← eg];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
end Reserves
end


-- begin SquareReserve
section
/-!
Quadratic capacity of a dense interval. Liuning Peng with OpenAI Codex.
The pairs need not be adjacent. An initial arrangement of six labels
gives successive differences 1, 2 and 4. Further pairs surround them.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {s r t m K n c : ℕ}

def segment (a l : ℕ) : Bag := ∑ i ∈ range l, ({a+i} : Bag)

lemma outer (a r : ℕ) :
    segment a (2*(r+1)) = segment (a+1) (2*r) + (({a} : Bag)+{a+(2*r+1)}) := by
  unfold segment
  rw [show 2*(r+1)=2*r+1+1 by omega,sum_range_succ,sum_range_succ']
  simp only [Nat.add_zero]
  have e : (∑ i ∈ range (2*r), ({a+(i+1)} : Bag)) =
      ∑ i ∈ range (2*r), ({a+1+i} : Bag) := by
    apply sum_congr rfl;intro i _
    rw [show a+(i+1)=a+1+i by omega]
  rw [e];ac_rfl

lemma square_after (m a r : ℕ) (seed : 2 ≤ s) :
    Adjust m (segment a (2*r)) s (s+r*r) := by
  induction r generalizing a with
  | zero =>
    rw [zero_mul,add_zero];exact Adjust.keep _ _ _
  | succ r ih =>
    rw [outer,show s+(r+1)*(r+1)=s+r*r+(2*r+1) by ring]
    apply (ih (a+1)).join
    have le : 2*r+1 ≤ s+r*r := by
      by_cases h : r≤1
      · rcases show r=0 ∨ r=1 by omega with rfl|rfl <;> omega
      · have := Nat.mul_le_mul_left r (show 2≤r by omega);omega
    exact Adjust.pair m a (by omega) le

lemma square_start (m a r : ℕ) (hr : 3 ≤ r) :
    Adjust m (segment a (2*r)) 1 (r*r-1) := by
  induction r,hr using Nat.le_induction generalizing a with
  | base =>
    have one := Adjust.pair (s:=1) (d:=1) m (a+3) le_rfl le_rfl
    have two := Adjust.pair (s:=2) (d:=2) m a (by omega) le_rfl
    have four := Adjust.pair (s:=4) (d:=4) m (a+1) (by omega) le_rfl
    have e : segment a 6 = (({a+3} : Bag)+{a+3+1})+({a}+{a+2})+({a+1}+{a+1+4}) := by
      simp only [segment,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
      rw [show a+3+1=a+4 by omega,show a+1+4=a+5 by omega]
      ac_rfl
    rw [show 2*3=6 by rfl,e]
    exact (one.join two).join four
  | succ r hr ih =>
    have large : 2*r+1 ≤ r*r-1 := by
      have h := Nat.mul_le_mul_left r hr
      omega
    have eq : (r+1)*(r+1)-1=r*r-1+(2*r+1) := by
      rw [show (r+1)*(r+1)=r*r+2*r+1 by ring];omega
    rw [outer,eq]
    exact (ih (a+1)).join (Adjust.pair m a (by omega) large)

lemma square_multi (m a r : ℕ) (hr : 3≤r) (ht : 1≤t) :
    Adjust m (t • segment a (2*r)) 1 (t*(r*r)-1) := by
  induction t,ht using Nat.le_induction with
  | base => rw [one_nsmul,one_mul];exact square_start m a r hr
  | succ t ht ih =>
    have big := Nat.mul_le_mul hr hr
    have le := Nat.mul_le_mul_right (r*r) ht
    rw [succ_nsmul,Nat.add_mul t 1,one_mul,show t*(r*r)+r*r-1=t*(r*r)-1+r*r by omega]
    exact ih.join (square_after m a r (by omega))

/-- A formulation for any inventory already split into m copies of a
reserve and the residual multiset. Neither part needs to be monotone. -/
theorem fixed_reserve {X A : Bag} (hm : 1≤m)
    (size : (X+m • A).card=n*m)
    (total : (X+m • A).sum=c*m)
    (support : ∀ i ∈ X+m • A, i≤K) (cap : Adjust m A 1 K) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=X+m • A := by
  have card : (m • A).card=m*A.card := by
    clear size total support cap hm
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,Multiset.card_add,ih,Nat.succ_mul]
  rw [Multiset.card_add,card,mul_comm m] at size
  have an : A.card≤n := Nat.le_of_mul_le_mul_right (by omega : A.card*m≤n*m) hm
  have len : X.card=(n-A.card)*m := by
    have e := congrArg (fun j => j*m) (Nat.sub_add_cancel an)
    change (n-A.card+A.card)*m=n*m at e
    rw [Nat.add_mul] at e;omega
  have win : Window m K X := by
    intro a _ b hb bad
    have := support b (by simp [hb]);omega
  obtain ⟨G,cg,eg,sg⟩ := chunks len win
  obtain ⟨F,cf,ef,sf⟩ := cap _ G cg sg
  rw [eg] at ef
  have val := exact_of_spread F sf (c:=c) (by rw [← Multiset.sum_sum,ef,total])
  refine ⟨F,fun i => ⟨(cf i).trans (Nat.sub_add_cancel an),?_,val i⟩,ef⟩
  intro x hx
  exact support x (by rw [← ef];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩)

theorem square {X : Bag} (hm : 1≤m) (size : X.card=n*m) (total : X.sum=c*m)
    (support : ∀ i ∈ X, i≤K) (a : ℕ) (hr : 3≤r) (ht : 1≤t)
    (large : K+1≤t*(r*r)) (avail : m • (t • segment a (2*r)) ≤ X) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=X := by
  obtain ⟨U,e⟩ := exists_add_of_le avail
  rw [add_comm] at e
  rw [e] at size total support ⊢
  exact fixed_reserve hm size total support ((square_multi m a r hr ht).down (by omega))
end Reserves
end


-- begin SquareCheck
section
#print axioms Reserves.allocate
#print axioms Reserves.run_grow
#print axioms Reserves.chunks
#print axioms Reserves.available
#print axioms Reserves.square_start
#print axioms Reserves.square_after
#print axioms Reserves.square_multi
#print axioms Reserves.square
end


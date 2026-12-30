import Fill
import Mathlib.Algebra.BigOperators.Intervals

namespace UniformStrip
abbrev Bag := Multiset ℕ
end UniformStrip

/-!
Two ways to list every sum in 0..p*j using p entries in 0..j.
Taking j copies of the first and one copy of the second gives exactly
the same number of occurrences of each label. No denominator is added
to an input instance. Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset
def line (l : ℕ) : Bag := ∑ i ∈ range l, ({i} : Bag)

inductive Bundle (p : ℕ) : Bag → Bag → Prop
  | empty : Bundle p 0 0
  | one {X : Bag} {v : ℕ} : X.card=p → X.sum=v → Bundle p X {v}
  | join {A B X Y : Bag} : Bundle p A X → Bundle p B Y → Bundle p (A+B) (X+Y)

variable {p j b : ℕ} {A X : Bag}

lemma Bundle.copies (h : Bundle p A X) (r : ℕ) : Bundle p (r • A) (r • X) := by
  induction r with
  | zero => simpa using (Bundle.empty (p:=p))
  | succ r ih => rw [succ_nsmul,succ_nsmul];exact ih.join h

lemma Bundle.batch (k : ℕ) (f g : ℕ → Bag) (h : ∀ i, i<k → Bundle p (f i) (g i)) :
    Bundle p (∑ i ∈ range k, f i) (∑ i ∈ range k, g i) := by
  induction k with
  | zero => simpa using (Bundle.empty (p:=p))
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).join (h k (by omega))

lemma dist (r k : ℕ) (f : ℕ → Bag) : r • (∑ i ∈ range k, f i) =
    ∑ i ∈ range k, r • f i := by
  induction r with
  | zero => simp
  | succ r ih => simp only [succ_nsmul,ih,sum_add_distrib]

lemma times (r k : ℕ) (A : Bag) : r • k • A = (r*k) • A := by
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul,ih,Nat.succ_mul,add_nsmul]

def near (p b i : ℕ) : Bag := (p-b) • ({i} : Bag)+b • ({i+1} : Bag)
def far (p j b i : ℕ) : Bag := b • ({0} : Bag)+(p-1-b) • ({j} : Bag)+{i}

lemma near_one (bp : b<p) (i : ℕ) : Bundle p (near p b i) {p*i+b} := by
  apply Bundle.one
  · simp only [near,Multiset.card_add,Multiset.nsmul_singleton,Multiset.card_replicate];omega
  · simp only [near,Multiset.sum_add,Multiset.nsmul_singleton,Multiset.sum_replicate,smul_eq_mul]
    have h := congrArg (fun r => r*i) (show p-b+b=p by omega)
    nlinarith only [h]

lemma far_one (bp : b<p) (j i : ℕ) : Bundle p (far p j b i) {(p-1-b)*j+i} := by
  apply Bundle.one
  · simp only [far,Multiset.card_add,Multiset.nsmul_singleton,Multiset.card_replicate,
      Multiset.card_singleton];omega
  · simp only [far,Multiset.sum_add,Multiset.nsmul_singleton,Multiset.sum_replicate,smul_eq_mul,
      Multiset.sum_singleton,mul_zero,zero_add]

lemma rect (k l : ℕ) :
    ∑ b ∈ range k, ∑ i ∈ range l, ({b*l+i} : Bag)=line (k*l) := by
  induction k with
  | zero => simp [line]
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,line,line,sum_range_add]

def grid (p j : ℕ) (f : ℕ → ℕ → Bag) : Bag := ∑ b ∈ range p, ∑ i ∈ range j, f b i

lemma near_grid (p j : ℕ) : Bundle p (grid p j (near p)) (line (p*j)) := by
  have h : Bundle p (grid p j (near p))
      (∑ b ∈ range p, ∑ i ∈ range j, ({i*p+b} : Bag)) := by
    apply Bundle.batch;intro b hb
    apply Bundle.batch;intro i _
    rw [mul_comm i p]
    exact near_one hb i
  rwa [sum_comm,rect,mul_comm j p] at h

lemma far_grid (p j : ℕ) : Bundle p (grid p j (far p j)) (line (p*j)) := by
  have h : Bundle p (grid p j (far p j))
      (∑ b ∈ range p, ∑ i ∈ range j, ({(p-1-b)*j+i} : Bag)) := by
    apply Bundle.batch;intro b hb
    apply Bundle.batch;intro i _
    exact far_one hb j i
  have e := sum_range_reflect (fun t => ∑ i ∈ range j, ({t*j+i} : Bag)) p
  rwa [e,rect] at h

lemma slice (j : ℕ) (bp : b<p) :
    j • (∑ i ∈ range j, near p b i) +
      (∑ i ∈ range j, far p j b i) + (j+1) • ({j} : Bag) =
      (p*j+1) • line (j+1) := by
  let tail : Bag := ∑ i ∈ range j, ({i+1} : Bag)
  have low : (∑ i ∈ range j, near p b i) = (p-b) • line j + b • tail := by
    simp only [near,line,tail,sum_add_distrib,dist]
  have high : (∑ i ∈ range j, far p j b i) =
      (j*b) • ({0} : Bag) + (j*(p-1-b)) • ({j} : Bag) + line j := by
    simp only [far,sum_add_distrib,sum_const,card_range,times,line]
  have e : line j+({j} : Bag)=line (j+1) := (sum_range_succ _ _).symm
  have d : tail+({0} : Bag)=line (j+1) := (sum_range_succ' _ _).symm
  have a : j*(p-1-b)+(j+1)=j*(p-b)+1 := by
    rw [show p-b=p-1-b+1 by omega,Nat.mul_succ,add_assoc]
  have c : j*(p-b)+1+j*b=p*j+1 := by
    have := congrArg (fun z => j*z) (show p-b+b=p by omega)
    nlinarith only [this]
  rw [low,high,nsmul_add,times,times]
  calc
    _ = (j*(p-b)+1) • line j + (j*(p-1-b)+(j+1)) • ({j} : Bag) +
        ((j*b) • tail+(j*b) • ({0} : Bag)) := by
      simp only [add_nsmul,one_nsmul];ac_rfl
    _ = _ := by rw [a,← nsmul_add,← nsmul_add,e,d,← add_nsmul,c]

lemma pooled (p j : ℕ) :
    j • grid p j (near p)+grid p j (far p j)+(j+1) • p • ({j} : Bag) =
      (p*(p*j+1)) • line (j+1) := by
  have e : (j+1) • p • ({j} : Bag)=∑ _ ∈ range p, (j+1) • ({j} : Bag) := by
    rw [sum_const,card_range,times,times,mul_comm]
  rw [grid,grid,e,dist,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range p, (p*j+1) • line (j+1) :=
      sum_congr rfl fun b hb => slice j (mem_range.mp hb)
    _ = _ := by rw [sum_const,card_range,times]

/-- Exact integer coupling of pooled uniform labels, for arbitrary arity. -/
theorem uniform (p j : ℕ) :
    Bundle p ((p*(p*j+1)) • line (j+1)) ((j+1) • line (p*j+1)) := by
  have last : Bundle p (p • ({j} : Bag)) {p*j} := by
    apply Bundle.one
    · rw [Multiset.nsmul_singleton,Multiset.card_replicate]
    · simp [Multiset.nsmul_singleton,Multiset.sum_replicate,smul_eq_mul]
  have h := (((near_grid p j).copies j).join (far_grid p j)).join (last.copies (j+1))
  rw [pooled,← succ_nsmul,← nsmul_add,
    show line (p*j)+({p*j} : Bag)=line (p*j+1) from (sum_range_succ _ _).symm] at h
  exact h
end UniformStrip

/-!
A uniform batch with one high label and p low labels in every row.
Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset OMA.S_finance_monotone_count_vector_blocks
abbrev Pool := Multiset Bag
variable {A X : Bag} {p j c n m : ℕ}

def tops (c : ℕ) : Bag →+ Bag := Multiset.mapAddMonoidHom (fun v => c-v)

lemma Bundle.rows (h : Bundle p A X) (le : ∀ i ∈ X, i≤c) :
    ∃ P : Pool, P.card=X.card ∧ P.sum=A+tops c X ∧ ∀ B ∈ P, IsBlock (p+1) c c B := by
  induction h with
  | empty => exact ⟨0,by simp⟩
  | @one U v count eq =>
    have vc := le v (by simp)
    let B := U + ({c-v} : Bag)
    have one : tops c {v}=({c-v} : Bag) := Multiset.map_singleton _ _
    refine ⟨{B},by simp,by rw [one,Multiset.sum_singleton],?_⟩
    intro Z hz
    rw [Multiset.mem_singleton.mp hz]
    refine ⟨by simp [B,count],?_,?_⟩
    · intro w hw
      rcases Multiset.mem_add.mp hw with l|r
      · have := Multiset.le_sum_of_mem l;omega
      · have : w=c-v := Multiset.mem_singleton.mp r;omega
    · rw [show B=U+({c-v} : Bag) from rfl,Multiset.sum_add,Multiset.sum_singleton,eq];omega
  | @join A B U V _ _ ih jh =>
    obtain ⟨P,sz,px,g⟩ := ih (fun v hv => le v (by simp [hv]))
    obtain ⟨Q,num,qx,k⟩ := jh (fun v hv => le v (by simp [hv]))
    refine ⟨P+Q,by rw [Multiset.card_add,Multiset.card_add,sz,num],
      by rw [Multiset.sum_add,px,qx,map_add];ac_rfl,?_⟩
    intro Y hy;exact (Multiset.mem_add.mp hy).elim (g Y) (k Y)

lemma enumerate (P : Pool) (card : P.card=m) :
    ∃ F : Fin m → Bag, ∑ i, F i=P.sum ∧ ∀ i, F i∈P := by
  induction P using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.card_zero] at card
    subst m;exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | cons x P ih =>
    rw [Multiset.card_cons] at card
    subst m
    obtain ⟨F,e,h⟩ := ih rfl
    refine ⟨Fin.cons x F,?_,?_⟩
    · rw [Fin.sum_univ_succ,Multiset.sum_cons];simp [e]
    · intro i;cases i using Fin.cases with
      | zero => simp
      | succ k => simp [h k]

lemma append {k : ℕ} {Y : Bag}
    (F : Fin m → Bag) (G : Fin k → Bag)
    (f : ∀ i, IsBlock n c c (F i)) (g : ∀ i, IsBlock n c c (G i))
    (ex : ∑ i, F i=X) (ey : ∑ i, G i=Y) :
    ∃ H : Fin (m+k) → Bag, (∀ i, IsBlock n c c (H i)) ∧ ∑ i, H i=X+Y := by
  let P := (univ : Finset (Fin m)).val.map F
  let Q := (univ : Finset (Fin k)).val.map G
  obtain ⟨H,e,mem⟩ := enumerate (P+Q) (show (P+Q).card=m+k by simp [P,Q])
  have px : P.sum=X := ex
  have qy : Q.sum=Y := ey
  refine ⟨H,?_,by rw [e,Multiset.sum_add,px,qy]⟩
  intro i
  rcases Multiset.mem_add.mp (mem i) with h|h
  · obtain ⟨u,_,w⟩ := Multiset.mem_map.mp h
    rw [← w];exact f u
  · obtain ⟨u,_,w⟩ := Multiset.mem_map.mp h
    rw [← w];exact g u

def strip (p c j : ℕ) : Bag :=
  (p*(p*j+1)) • line (j+1) + (j+1) • tops c (line (p*j+1))

theorem strip_blocks (jc : p*j≤c) :
    ∃ F : Fin ((j+1)*(p*j+1)) → Bag, (∀ i, IsBlock (p+1) c c (F i)) ∧
      ∑ i, F i=strip p c j := by
  have stock (x) (hx : x∈(j+1) • line (p*j+1)) : x≤c := by
    have sub (l : ℕ) (a : x ∈ l • line (p*j+1)) : x∈line (p*j+1) := by
      induction l with
      | zero => simp at a
      | succ l ih => rw [succ_nsmul] at a;exact (Multiset.mem_add.mp a).elim ih id
    obtain ⟨v,hv,eq⟩ := Multiset.mem_sum.mp (sub _ hx)
    have := mem_range.mp hv
    have : x=v := Multiset.mem_singleton.mp eq
    omega
  obtain ⟨P,sz,e,h⟩ := (uniform p j).rows stock
  have k : P.card=(j+1)*(p*j+1) := by
    rw [sz,Multiset.card_nsmul,line,Multiset.card_sum]
    simp
  obtain ⟨F,w,mem⟩ := enumerate P k
  rw [map_nsmul] at e
  exact ⟨F,fun i => h _ (mem i),w.trans e⟩
end UniformStrip

/-!
An exact descent by a pair of separated intervals. The residual inventory
is nonincreasing on the original support and the number of blocks removed
is prescribed by the strip. Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {c p j m : ℕ}

def low (p j v : ℕ) := if v≤j then p*(p*j+1) else 0
def high (p c j v : ℕ) := if c-p*j≤v then j+1 else 0
def Sol (p c m : ℕ) (y : ℕ → ℕ) :=
  ∃ F : Fin m → Bag, (∀ i, IsBlock (p+1) c c (F i)) ∧ ∑ i, F i=countMultiset c y

lemma low_stock (jc : j≤c) (p) :
    countMultiset c (low p j) = (p*(p*j+1)) • line (j+1) := by
  rw [countMultiset,line,dist]
  rw [← sum_subset (range_mono (show j+1≤c+1 by omega))
    (f:=fun i => Multiset.replicate (low p j i) i)
    (by intro i _ ni;rw [mem_range] at ni;simp [low,show ¬ i≤j by omega])]
  apply sum_congr rfl;intro i hi
  rw [Multiset.nsmul_singleton,low,if_pos (by have := mem_range.mp hi;omega)]

lemma high_stock (jc : p*j≤c) :
    countMultiset c (high p c j) = (j+1) • tops c (line (p*j+1)) := by
  rw [countMultiset,line,map_sum,dist]
  conv_lhs => arg 1;rw [show c+1=c-p*j+(p*j+1) by omega]
  rw [sum_range_add,sum_eq_zero (s:=range (c-p*j)) (by
    intro i hi
    have := mem_range.mp hi
    simp [high,show ¬c-p*j≤i by omega]),zero_add]
  conv_rhs => rw [← sum_range_reflect (fun i => (j+1) • tops c ({i} : Bag)) (p*j+1)]
  apply sum_congr rfl;intro i hi
  have := mem_range.mp hi
  have e (x : ℕ) : tops c {x} = {c-x} := Multiset.map_singleton _ _
  rw [e,Multiset.nsmul_singleton,high,if_pos (by omega),
    show c-(p*j+1-1-i)=c-p*j+i by omega]

lemma strip_count (jc : j≤c) (pc : p*j≤c) :
    countMultiset c (fun v => low p j v+high p c j v) = strip p c j := by
  rw [strip,← low_stock jc,← high_stock pc,countMultiset,countMultiset,countMultiset,
    ← sum_add_distrib]
  apply sum_congr rfl;intro i hi;rw [Multiset.replicate_add]

/-- A family with two plateaus, covering every arity p+1. -/
theorem plateaus (p j : ℕ) :
    Sol p (p*j+j+1) ((j+1)*(p*j+1))
      (fun v => if v≤j then p*(p*j+1) else j+1) := by
  obtain ⟨F,f,e⟩ := strip_blocks (show p*j≤p*j+j+1 by omega)
  refine ⟨F,f,?_⟩
  rw [e,← strip_count (by omega) (by omega),countMultiset,countMultiset]
  apply sum_congr rfl; intro i hi
  congr 1
  unfold low high;split_ifs <;> omega

/-- A sufficient descent. Once the strictly smaller residual is solved,
append the known strip to recover a partition with exactly m rows. -/
theorem peel (space : p*j+j<c) (y : ℕ → ℕ) (hy : ∀ v, v<c → y (v+1)≤y v)
    (size : ∑ v ∈ range (c+1), y v=(p+1)*m) (total : ∑ v ∈ range (c+1), v*y v=c*m)
    (drop : y (j+1)+p*(p*j+1) ≤ y j) (top : j+1≤y c) :
    ∃ t : ℕ, ∃ z : ℕ → ℕ, t+(j+1)*(p*j+1)=m ∧ t<m ∧
      (∀ v, v<c → z (v+1)≤z v) ∧ ∑ v ∈ range (c+1), z v=(p+1)*t ∧
      ∑ v ∈ range (c+1), v*z v=c*t ∧ (Sol p c t z → Sol p c m y) := by
  let z v := y v-low p j v-high p c j v
  have down (a b : ℕ) (ab : a≤b) (bc : b≤c) : y b≤y a := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hy b (by omega)).trans (ih (by omega))
  have mono (v : ℕ) (vc : v<c) : z (v+1)≤z v := by
    have h := hy v vc
    by_cases eq : v=j
    · subst v;unfold z low high;split_ifs <;> omega
    · unfold z low high;split_ifs <;> omega
  have split (v : ℕ) (vc : v≤c) : y v=z v+(low p j v+high p c j v) := by
    have wt := down _ _ vc le_rfl
    by_cases lo : v≤j
    · have := down _ _ lo (by omega);unfold z low high;split_ifs <;> omega
    · unfold z low high;split_ifs <;> omega
  have eq : countMultiset c y=countMultiset c z+strip p c j := by
    rw [← strip_count (by omega) (by omega),countMultiset,countMultiset,countMultiset,
      ← sum_add_distrib]
    apply sum_congr rfl;intro i hi
    rw [← Multiset.replicate_add,← split i (by have := mem_range.mp hi;omega)]
  obtain ⟨F,good,stock⟩ := strip_blocks (show p*j≤c by omega)
  let b := (j+1)*(p*j+1)
  have pb : 0<b := Nat.mul_pos (by omega) (by omega)
  have len : (strip p c j).card=(p+1)*b := by
    rw [← stock,Multiset.card_sum]
    calc
      _ = ∑ _i : Fin b, (p+1) := sum_congr rfl fun i _ => (good i).1
      _ = _ := by simp [mul_comm]
  have wt : (strip p c j).sum=c*b := by
    rw [← stock,Multiset.sum_sum]
    calc
      _ = ∑ _i : Fin b, c := sum_congr rfl fun i _ => (good i).2.2
      _ = _ := by simp [mul_comm]
  have mass (u : ℕ → ℕ) : (countMultiset c u).card=∑ i ∈ range (c+1), u i := by
    simp only [countMultiset,Multiset.card_sum,Multiset.card_replicate]
  have weights (u : ℕ → ℕ) : (countMultiset c u).sum=∑ i ∈ range (c+1), i*u i := by
    simp only [countMultiset,Multiset.sum_sum,Multiset.sum_replicate,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [← mass,eq,Multiset.card_add,len,mass] at size
  rw [← weights,eq,Multiset.sum_add,wt,weights] at total
  let t := m-b
  have bm : b≤m := Nat.le_of_mul_le_mul_left (by omega : (p+1)*b≤(p+1)*m) (by omega)
  have mt : t+b=m := Nat.sub_add_cancel bm
  refine ⟨t,z,mt,by omega,mono,?_,?_,?_⟩
  · have e : (p+1)*t+(p+1)*b=(p+1)*m := by rw [← Nat.mul_add,mt]
    omega
  · have e : c*t+c*b=c*m := by rw [← Nat.mul_add,mt]
    omega
  · rintro ⟨G,g,a⟩
    have ab : ∃ H : Fin (t+b) → Bag, (∀ i, IsBlock (p+1) c c (H i)) ∧
        ∑ i, H i=countMultiset c z+strip p c j := append G F g good a stock
    rw [mt,← eq] at ab
    exact ab
end UniformStrip

#print axioms UniformStrip.near_grid
#print axioms UniformStrip.far_grid
#print axioms UniformStrip.pooled
#print axioms UniformStrip.uniform
#print axioms UniformStrip.strip_blocks
#print axioms UniformStrip.plateaus
#print axioms UniformStrip.peel

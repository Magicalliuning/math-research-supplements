import OMAReductions.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `finance-monotone-count-vector-blocks.R2.H2.R1.H2.R1.H1` (`c ≤ 2 * n`)

Credit: @Magicalliuning
Liuning Peng with OpenAI Codex and Antigravity. The integer conjecture is
due to Ali Denewade. The original Lean statement is by @SkylerIreland.

Unconditionally resolves Denewade 2.27 throughout `c ≤ 2 * n` (all `n ≥ 2`, `K ≥ 1`, `m ≥ 1`,
`K ≤ c ≤ 2 * n`, nonincreasing `y_0 ≥ ⋯ ≥ y_K ≥ 0`), closing `R2.H2.R1.H2.R1.H1` completely.
Based on the verified `Twice.lean` formalization (`Magicalliuning/math-research-supplements`,
`increments/blocks/Twice.lean`, following the positive grouping and length-repair arguments of
@Alex-Bouchet).
-/

namespace OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1_H1

-- ==================== Positive.lean ====================
section Mod_Positive
/-!
Equal sums before fixing cardinalities. Liuning Peng, with OpenAI Codex.
Pairing high values with their complements follows the discussion by
@Alex-Bouchet on the Left to Solve parent board, note 3261366.
Even targets allow a further descent by folding the half-sum packets.
-/
open Finset
namespace PositiveBlocks
abbrev Bag := Multiset ℕ

inductive Pack (c : ℕ) : Bag → Prop
  | empty : Pack c 0
  | cons {B R : Bag} : B.sum = c → Pack c R → Pack c (B+R)

variable {c m n K : ℕ} {X Y : Bag}

theorem Pack.single (h : X.sum = c) : Pack c X := by
  simpa using (Pack.cons h Pack.empty)

theorem Pack.add (x : Pack c X) (y : Pack c Y) : Pack c (X+Y) := by
  induction x with
  | empty => simpa using y
  | cons h _ ih => rw [add_assoc]; exact .cons h ih

theorem Pack.copies (x : Pack c X) (r : ℕ) : Pack c (r • X) := by
  induction r with
  | zero => simpa using (Pack.empty (c:=c))
  | succ r ih => rw [succ_nsmul]; exact ih.add x

theorem Pack.batch {α : Type} (s : Finset α) (f : α → Bag) (h : ∀ i ∈ s, Pack c (f i)) :
    Pack c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pack.divides (x : Pack c X) : c ∣ X.sum := by
  induction x with
  | empty => simp
  | cons h _ ih => rw [Multiset.sum_add,h]; exact dvd_add (dvd_refl _) ih

theorem Pack.index (x : Pack c X) (pos : 0 < c) (tot : X.sum = c*m) :
    ∃ B : Fin m → Bag, (∀ i, (B i).sum = c) ∧ ∑ i, B i = X := by
  induction x generalizing m with
  | empty =>
    have me : m = 0 := by simp [pos.ne'] at tot; exact tot
    subst m
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
  | @cons B R h _ ih =>
    rw [Multiset.sum_add,h] at tot
    cases m with
    | zero => simp at tot; omega
    | succ m =>
      rw [Nat.mul_succ] at tot
      obtain ⟨f,hf,e⟩ := ih (m:=m) (by omega)
      refine ⟨Fin.cons B f,?_,?_⟩
      · intro i
        exact Fin.cases (by simpa using h) (fun j => by simpa using hf j) i
      · rw [Fin.sum_univ_succ]; simp [e]

theorem Pack.fold (pos : 0 < c) (x : Pack c X) (h : c+c ∣ X.sum) : Pack (c+c) X := by
  obtain ⟨r,hr⟩ := h
  induction r generalizing X with
  | zero =>
    cases x with
    | empty => exact .empty
    | cons hx _ => rw [Multiset.sum_add,hx,mul_zero] at hr; omega
  | succ r ih =>
    rw [Nat.mul_succ] at hr
    cases x with
    | empty => simp at hr; omega
    | @cons B R hb rest =>
      rw [Multiset.sum_add,hb] at hr
      cases rest with
      | empty => simp at hr; omega
      | @cons D T hd rem =>
        rw [Multiset.sum_add,hd] at hr
        rw [← add_assoc]
        exact .cons (by rw [Multiset.sum_add,hb,hd]) (ih rem (by omega))

def band (k : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range k, Multiset.replicate (y (i+1)) (i+1)

def Down (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → y j ≤ y i

def Core (c : ℕ) : Prop :=
  ∀ k : ℕ, 2*k < c → ∀ y : ℕ → ℕ, Down k y → c ∣ (band k y).sum → Pack c (band k y)

def All (c : ℕ) : Prop :=
  ∀ y : ℕ → ℕ, Down c y → c ∣ (band c y).sum → Pack c (band c y)

lemma truncate {k l : ℕ} (y : ℕ → ℕ) (kl : k ≤ l) :
    ∃ z, (Down k y → Down l z) ∧ band l z = band k y := by
  let z := fun i => if i ≤ k then y i else 0
  refine ⟨z,?_,?_⟩
  · intro hy i j hi ij _
    dsimp [z]
    split_ifs <;> first | omega | exact hy i j hi ij (by omega)
  · unfold band
    rw [← sum_subset (range_mono kl) (f := fun i => Multiset.replicate (z (i+1)) (i+1)) (by
      intro i _ ni
      simp only [mem_range] at ni
      simp [z,show ¬ i+1 ≤ k by omega])]
    exact sum_congr rfl fun i hi => by simp [z,show i+1 ≤ k from mem_range.mp hi]

lemma All.small (h : All c) (hk : K ≤ c) (y : ℕ → ℕ) (hy : Down K y)
    (dv : c ∣ (band K y).sum) : Pack c (band K y) := by
  obtain ⟨z,d,e⟩ := truncate y hk
  rw [← e] at dv ⊢
  exact h z (d hy) dv

lemma paired {k : ℕ} (y : ℕ → ℕ) (hy : Down c y) (hc : 2*k < c) :
    ∃ (z : ℕ → ℕ) (B : Bag), Down k z ∧ Pack c B ∧
      band c y = band k z + (∑ i ∈ range (c-1-k-k),
        Multiset.replicate (y (k+i+1)) (k+i+1)) + B := by
  let z := fun i => y i - y (c-i)
  let f := fun i => Multiset.replicate (y (c-(i+1))) (i+1) +
    Multiset.replicate (y (c-(i+1))) (c-(i+1))
  let R := Multiset.replicate (y c) c
  refine ⟨z,(∑ i ∈ range k, f i) + R,?_,?_,?_⟩
  · intro i j hi ij jk
    have a := hy i j hi ij (by omega)
    have b := hy (c-j) (c-i) (by omega) (by omega) (by omega)
    unfold z; omega
  · apply Pack.add
    · apply Pack.batch
      intro i hi
      have := mem_range.mp hi
      have e : Pack c (({i+1} : Bag) + {c-(i+1)}) :=
        .single (by rw [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]; omega)
      simpa only [nsmul_add,Multiset.nsmul_singleton] using e.copies (y (c-(i+1)))
    · simpa only [Multiset.nsmul_singleton] using
        (Pack.single (X:=({c} : Bag)) (c:=c) (by simp)).copies (y c)
  · let g := fun i => Multiset.replicate (y (i+1)) (i+1)
    have eq : band c y = (∑ i ∈ range k, g i) +
        (∑ i ∈ range (c-1-k-k), g (k+i)) +
        (∑ i ∈ range k, g (c-1-k+i)) + R := by
      have ac : c = ((k+(c-1-k-k))+k)+1 := by omega
      change ∑ i ∈ range c, g i = _
      conv_lhs => rw [ac, sum_range_succ, sum_range_add, sum_range_add]
      rw [show k+(c-1-k-k) = c-1-k by omega,show c-1-k+k = c-1 by omega]
      simp only [g,show c-1+1 = c by omega,R]
    have both : (∑ i ∈ range k, g i) + (∑ i ∈ range k, g (c-1-k+i)) =
        band k z + (∑ i ∈ range k, f i) := by
      rw [← sum_range_reflect (fun i => g (c-1-k+i)) k]
      unfold band
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      have le := hy (i+1) (c-(i+1)) (by omega) (by omega) (by omega)
      unfold f g z
      rw [show c-1-k+(k-1-i)+1 = c-(i+1) by omega,← add_assoc,
        ← Multiset.replicate_add,Nat.sub_add_cancel le]
    rw [eq]
    change _ = band k z + (∑ i ∈ range (c-1-k-k), g (k+i)) + _
    conv_lhs => rw [add_right_comm (∑ i ∈ range k, g i),both]
    ac_rfl

theorem odd_target {d : ℕ} (h : Core (2*d+1)) : All (2*d+1) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d) y hy (by omega)
  rw [show 2*d+1-1-d-d = 0 by omega,range_zero,sum_empty,add_zero] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  exact (h d (by omega) z hz ((Nat.dvd_add_iff_left hB.divides).mpr dv)).add hB

theorem even_target {d : ℕ} (hd : 0 < d) (h : All d) : All (d+d) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d-1) y hy (by omega)
  rw [show d+d-1-(d-1)-(d-1) = 1 by omega,sum_range_one,Nat.add_zero,
    Nat.sub_add_cancel hd] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  have all := (Nat.dvd_add_iff_left hB.divides).mpr dv
  have mid : Pack d (Multiset.replicate (y d) d) := by
    simpa only [Multiset.nsmul_singleton] using
      (Pack.single (X:=({d} : Bag)) (c:=d) (by simp)).copies (y d)
  have half := dvd_trans (dvd_add (dvd_refl d) (dvd_refl d)) all
  rw [Multiset.sum_add] at half
  have fine := h.small (Nat.sub_le d 1) z hz ((Nat.dvd_add_iff_left mid.divides).mpr half)
  exact ((fine.add mid).fold hd all).add hB

theorem powers (c : ℕ) (pos : 0 < c) (h : All c) (j : ℕ) :
    All (2^j*c) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hp : 0 < 2^j*c := Nat.mul_pos (pow_pos (by omega) j) pos
    rw [pow_succ',mul_assoc,two_mul]
    exact even_target hp ih

theorem core_equiv : (∀ d : ℕ, Core (2*d+1)) ↔ (∀ c : ℕ, 0 < c → All c) := by
  constructor
  · intro odd c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro pos
      rcases show c = c/2+c/2 ∨ c = 2*(c/2)+1 by omega with e|e
      · exact e.symm ▸ even_target (d:=c/2) (by omega) (ih _ (by omega) (by omega))
      · exact e.symm ▸ odd_target (odd (c/2))
  · intro h d k hk y hy dv
    exact (h (2*d+1) (by omega)).small (by omega) y hy dv

theorem unit : All 1 := by
  apply odd_target (d:=0)
  intro k hk y _ _
  have : k = 0 := by omega
  subst k
  simp [band]
  exact .empty

theorem dyadic (j : ℕ) : All (2^j) := by simpa using powers 1 (by omega) unit j

end PositiveBlocks
end Mod_Positive

-- ==================== Savings.lean ====================
section Mod_Savings
/-!
Repairing length by exchanging a positive entry for several smaller ones.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet, parent board
notes 3261370 and 3262445. Each stored index p stands for p+1.
-/
namespace Savings
open Finset
abbrev Bag := Multiset ℕ
abbrev Pool := Multiset Bag
def weight (B : Bag) := B.sum+B.card
def loss (s : ℕ) (B : Bag) := s-B.sum
def cost (s : ℕ) (P : Pool) := (P.map (loss s)).sum
def Pos (B : Bag) := ∀ x ∈ B, 1 ≤ x

structure Legal (c : ℕ) (B : Bag) : Prop where
  pos : Pos B
  cap : weight B ≤ c

structure Best (c s : ℕ) (P : Pool) : Prop where
  ok : ∀ B ∈ P, Legal c B
  best : ∀ Q : Pool, Q.card = P.card → Q.sum = P.sum →
    (∀ B ∈ Q, Legal c B) → cost s P ≤ cost s Q

variable {c s : ℕ} {A B D E : Bag} {P : Pool}

lemma minimize (s : ℕ) (P : Pool) (ok : ∀ B ∈ P, Legal c B) :
    ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧ Best c s Q := by
  classical
  let H (r : ℕ) := ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧
    (∀ B ∈ Q, Legal c B) ∧ cost s Q = r
  have h : ∃ r, H r := ⟨_,P,rfl,rfl,ok,rfl⟩
  obtain ⟨Q,hq,eq,oq,cq⟩ := Nat.find_spec h
  refine ⟨Q,hq,eq,oq,?_⟩
  intro R cr er hr
  rw [cq]
  exact Nat.find_min' h ⟨R,cr.trans hq,er.trans eq,hr,rfl⟩

lemma pos_add : Pos (A+B) ↔ Pos A ∧ Pos B := by
  simp [Pos,Multiset.mem_add,or_imp,forall_and]
lemma pos_cons {p : ℕ} : Pos (p ::ₘ A) ↔ 1 ≤ p ∧ Pos A := by
  simp [Pos,Multiset.mem_cons,or_imp,forall_and]

lemma Pos.le (h : Pos B) : B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨px,pb⟩ := pos_cons.mp h
    have := ih pb
    rw [Multiset.sum_cons,Multiset.card_cons]
    omega

lemma weight_add (B D : Bag) : weight (B+D) = weight B + weight D := by
  simp only [weight,Multiset.sum_add,Multiset.card_add]; omega
lemma weight_cons (x : ℕ) (B : Bag) : weight (x ::ₘ B) = weight B+x+1 := by
  simp only [weight,Multiset.sum_cons,Multiset.card_cons]; omega

lemma Pos.enough (h : Pos B) (sc : 2*s ≤ c) (short : B.sum < s) :
    ∀ v ∈ B, v+1 ≤ c-weight B := by
  intro v hv
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hv
  rw [e] at h short ⊢
  have := (pos_cons.mp h).2.le
  rw [Multiset.sum_cons] at short
  rw [weight_cons,weight]
  omega

lemma take {t u : ℕ} (B : Bag) (pos : 1 ≤ t) (fit : t ≤ weight B + u)
    (_free : 1 ≤ u) (h : ∀ v ∈ B, v+1 ≤ u) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q < t ∧ t ≤ weight Q+u := by
  induction B using Multiset.induction_on generalizing t with
  | empty => exact ⟨0,0,by simp,by simp [weight]; omega,fit⟩
  | cons v B ih =>
    by_cases small : t ≤ u
    · exact ⟨0,v ::ₘ B,by simp,by simp [weight]; omega,by simpa [weight]⟩
    have := h v (by simp)
    rw [weight_cons] at fit
    obtain ⟨Q,R,eq,wq,qu⟩ := ih (t:=t-(v+1)) (by omega) (by omega)
      (fun x hx => h x (by simp [hx]))
    exact ⟨v ::ₘ Q,R,by rw [eq,Multiset.cons_add],by rw [weight_cons];omega,
      by rw [weight_cons];omega⟩

theorem shorten {p : ℕ} (hB : Legal c B) (bad : B.sum < s) (sc : 2*s ≤ c)
    (pp : 1 ≤ p) (pc : p+1 ≤ c) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q ≤ p ∧ Legal c (p ::ₘ R) ∧
      loss s (p ::ₘ R) < loss s B := by
  have le := hB.pos.le
  have enough := hB.pos.enough sc bad
  have slack : 1 ≤ c-weight B := by unfold weight;omega
  obtain ⟨Q,R,e,wq,qu⟩ := take (t:=p+1) B (by omega) (by omega) slack enough
  have pos := hB.pos
  rw [e,pos_add] at pos
  rw [e,weight_add] at slack qu
  have gain : Q.sum < p := by
    by_cases z : Q.card = 0
    · rw [Multiset.card_eq_zero.mp z];simp;omega
    · unfold weight at wq;omega
  refine ⟨Q,R,e,by omega,⟨pos_cons.mpr ⟨pp,pos.2⟩,by rw [weight_cons];omega⟩,?_⟩
  rw [e,Multiset.sum_add] at bad
  simp only [loss,Multiset.sum_cons,e,Multiset.sum_add]
  omega

lemma no_single (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s) (sc : 2*s ≤ c)
    {p : ℕ} (hd : p ::ₘ D ∈ P) : D.sum < s := by
  by_contra! big
  have leg := h.ok _ hd
  have ⟨pp,pd⟩ := pos_cons.mp leg.pos
  have le := leg.cap
  rw [weight_cons] at le
  obtain ⟨Q,R,e,wq,lg,im⟩ := shorten (h.ok _ hb) bad sc pp (by omega : p+1 ≤ c)
  have pq : Pos Q := (pos_add.mp (e ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have neq : p ::ₘ D ≠ B := by
    intro he
    rw [← he,Multiset.sum_cons] at bad; omega
  obtain ⟨P',eP⟩ := Multiset.exists_cons_of_mem hb
  rw [eP,Multiset.mem_cons] at hd
  obtain ⟨P'',eP'⟩ := Multiset.exists_cons_of_mem (hd.resolve_left neq)
  have pool := eP.trans (congrArg (fun U => B ::ₘ U) eP')
  have replace := h.best ((p ::ₘ R) ::ₘ (Q+D) ::ₘ P'') (by simp [pool])
    (by simp only [pool,Multiset.sum_cons,e];simp only [← Multiset.singleton_add]; ac_rfl)
    (by
      intro X hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact lg
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact ⟨pos_add.mpr ⟨pq,pd⟩,by rw [weight_add]; omega⟩
      · exact h.ok _ (by rw [pool];simp [hx]))
  have ez : loss s (Q+D) = 0 := by unfold loss; rw [Multiset.sum_add]; omega
  simp only [pool,cost,Multiset.map_cons,Multiset.sum_cons,ez] at replace
  change loss s B + (loss s (p ::ₘ D) + cost s P'') ≤ loss s (p ::ₘ R) + (0+cost s P'') at replace
  omega
end Savings
end Mod_Savings

-- ==================== Charge.lean ====================
section Mod_Charge
/-!
Two integer prices for the length-repair argument. All prices are doubled.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet's notes 3261370
and 3262445 on the Denewade 2.27 board. At the midpoint of an odd threshold
the second price is 6 times the midpoint index except for s=3.
-/
open Finset
namespace Savings

def raw (i : ℕ) := 4*i+2

def price (c s : ℕ) (second : Bool) (i : ℕ) :=
  if s ≤ i then 2*(c+s)
  else if second = true ∧ s ≤ 2*i+1 then min (3*s) (6*i+(if s=3 then 2 else 0))
  else raw i

def charge (f : ℕ → ℕ) : Bag →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

lemma charge_cons (f : ℕ → ℕ) (p : ℕ) (D : Bag) :
    charge f (p ::ₘ D) = f p + charge f D := by
  change ((p ::ₘ D).map f).sum = f p + (D.map f).sum
  simp

lemma bound {f g : ℕ → ℕ} {A : Bag} (h : ∀ i ∈ A, f i ≤ g i) :
    charge f A ≤ charge g A := Multiset.sum_map_le_sum_map f g h

lemma raw_total (A : Bag) : charge raw A = 4*A.sum + 2*A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons i A ih =>
    rw [charge_cons,ih,Multiset.sum_cons,Multiset.card_cons,raw];omega

lemma range_raw (j : ℕ) :
    ∑ i ∈ range j, raw (i+1) = 2*j*(j+2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih,raw]; ring

lemma lower_range (c s : ℕ) (second : Bool) (j : ℕ) (hj : j < s) :
    2*j*(j+2) ≤ ∑ i ∈ range j, price c s second (i+1) := by
  by_cases first : second = false ∨ 2*j+1 < s
  · rw [← range_raw]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have ne : ¬(second = true ∧ s ≤ 2*(i+1)+1) := by
      rcases first with e|e
      · simp [e]
      · omega
    rw [price,if_neg (by omega),if_neg ne]
  have sec : second = true := by cases second <;> simp_all
  subst second
  let r := s/2
  have er : s=2*r ∨ s=2*r+1 := by dsimp [r];omega
  by_cases z : s ≤ 1
  · have : j=0 := by omega
    simp [this]
  have small : ∑ i ∈ range (r-1), price c s true (i+1) = 2*(r-1)*(r-1+2) := by
    rw [← range_raw]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold price; split_ifs <;> first | rfl | omega
  have mid : price c s true r = min (3*s) (6*r+(if s=3 then 2 else 0)) := by
    rw [price,if_neg (by omega),if_pos ⟨rfl,by omega⟩]
  have th : ∑ i ∈ range r, price c s true (i+1) =
      2*(r-1)*(r-1+2) + min (3*s) (6*r+(if s=3 then 2 else 0)) := by
    have eq := sum_range_succ (fun i => price c s true (i+1)) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),small,mid] at eq
    exact eq
  let t := j-r
  have jt : j=r+t := by dsimp [t]; omega
  have tail : (∑ i ∈ range t, price c s true (r+i+1)) = t*(3*s) := by
    calc
      _ = ∑ _i ∈ range t, 3*s := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [price,if_neg (by omega),if_pos ⟨rfl,by omega⟩,min_eq_left (by omega)]
      _ = _ := by simp
  rw [jt,sum_range_add,th,tail]
  have eq : r-1+1 = r := by omega
  rcases er with er|er
  · rw [min_eq_left (by omega)]
    have le : t+1 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left (t+1) le]
  · rw [min_eq_right (by split_ifs <;> omega)]
    have le : t ≤ r := by omega
    split_ifs with h3
    · nlinarith [Nat.mul_le_mul_left t le]
    · have rr : 2 ≤ r := by omega
      nlinarith [Nat.mul_le_mul_left t le]

lemma price_range {c s : ℕ} (ps : 1 ≤ s) (second : Bool) (j : ℕ) (jc : j < c) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, price c s second (i+1) := by
  rw [range_raw]
  rcases lt_or_ge j s with h|h
  · exact lower_range _ _ _ _ h
  let t := j-(s-1)
  have jt : j=s-1+t := by dsimp [t]; omega
  have tail : (∑ i ∈ range t, price c s second (s-1+i+1)) = t*(2*(c+s)) := by
    calc
      _ = ∑ _i ∈ range t, 2*(c+s) := sum_congr rfl fun _ _ => if_pos (by omega)
      _ = _ := by simp
  rw [jt,sum_range_add,tail]
  have lr := lower_range c s second (s-1) (by omega)
  have e : s-1+1 = s := by omega
  have le : s-1+t+1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left t le]

lemma sum_bound {A : Bag} {f : ℕ → ℕ} {r : ℕ} (h : ∀ i ∈ A, f i ≤ r*i) :
    charge f A ≤ r*A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    have le := ih (fun i hi => h i (by simp [hi]))
    rw [charge_cons,Multiset.sum_cons,mul_add]
    exact Nat.add_le_add (h x (by simp)) le

lemma strict_bad {c s : ℕ} {B : Bag} (pos : Pos B) (bad : B.sum < s)
    (sc : 2*s ≤ c) (u : Bool) : charge (price c s u) B < 2*(c+s) := by
  have test (i) (hi : i ∈ B) : i < s := by
    obtain ⟨T,h⟩ := Multiset.exists_cons_of_mem hi
    rw [h,Multiset.sum_cons] at bad; omega
  by_cases three : s = 3
  · have le : charge (price c s u) B ≤ 8*B.sum := by
      apply sum_bound
      intro i hi
      have := pos i hi
      rw [price,if_neg (not_le_of_gt (test i hi))]
      unfold raw; split_ifs <;> omega
    omega
  · have le : charge (price c s u) B ≤ 6*B.sum := by
      apply sum_bound
      intro i hi
      have := pos i hi
      rw [price,if_neg (not_le_of_gt (test i hi)),if_neg three]
      unfold raw; split_ifs <;> omega
    omega

def Tight (s : ℕ) (B : Bag) := ∀ i R, B = i ::ₘ R → R.sum < s

lemma min_item {B : Bag} (pos : 1 ≤ B.card) :
    ∃ i R, B = i ::ₘ R ∧ ∀ j ∈ B, i ≤ j := by
  have ne : B.toFinset.Nonempty := by
    by_contra! emp
    have eq : B=0 := by simpa using emp
    simp [eq] at pos
  let i := B.toFinset.min' ne
  have mem : i ∈ B := Multiset.mem_toFinset.mp (Finset.min'_mem _ ne)
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem mem
  exact ⟨i,R,e,fun j hj => Finset.min'_le _ j (Multiset.mem_toFinset.mpr hj)⟩

lemma card_cost {B : Bag} {a : ℕ} (h : ∀ j ∈ B, a ≤ j) :
    a*B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons,Nat.mul_succ]; omega

lemma three_bound {s : ℕ} {B : Bag} (pos : Pos B) (tight : Tight s B)
    (size : 3 ≤ B.card) : charge raw B ≤ 6*s := by
  obtain ⟨i,R,e,lo⟩ := min_item (B:=B) (by omega)
  have pi := pos i (by rw [e];simp)
  have cap := tight i R e
  have lin := card_cost (B:=R) (a:=i) (fun j hj => lo j (by rw [e]; simp [hj]))
  rw [e,Multiset.card_cons] at size
  rw [raw_total,e,Multiset.sum_cons,Multiset.card_cons]
  nlinarith [Nat.mul_le_mul (show 1 ≤ i by omega) (show 2 ≤ R.card by omega),
    Nat.mul_le_mul_left (i-1) (show 2 ≤ R.card by omega),
    show i-1+1=i by omega]

end Savings
end Mod_Charge

-- ==================== Donors.lean ====================
section Mod_Donors
/-!
Donor shapes forced by the two prices. Liuning Peng with OpenAI Codex,
following @Alex-Bouchet's length repair (parent board 3262445).
-/
namespace Savings
open Finset
variable {c s : ℕ} {D : Bag}

lemma minimum_two {u : Bool} (sc : 2*s ≤ c) (pos : Pos D)
    (big : 2*(c+s) < charge (price c s u) D) : 2 ≤ D.card := by
  by_contra! tiny
  induction D using Multiset.induction_on with
  | empty => simp at big
  | cons a D _ =>
    rw [Multiset.card_cons] at tiny
    have z := Multiset.card_eq_zero.mp (show D.card = 0 by omega)
    rw [charge_cons,z,map_zero] at big
    unfold price raw at big
    split_ifs at big <;> omega

lemma other_small (tight : Tight s D) (two : 2 ≤ D.card) (_pos : Pos D) :
    ∀ p ∈ D, p < s := by
  intro p hp
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hp
  rw [e,Multiset.card_cons] at two
  obtain ⟨u,R,eq,_⟩ := min_item (B:=T) (by omega)
  rw [eq,Multiset.cons_swap] at e
  have := tight u _ e
  rw [Multiset.sum_cons] at this
  omega

lemma price_eq {f g : ℕ → ℕ} (same : ∀ i ∈ D, f i = g i) :
    charge f D = charge g D := by
  change (D.map f).sum = (D.map g).sum
  rw [Multiset.map_congr rfl same]

lemma first_pair (sc : 2*s ≤ c) (pos : Pos D) (tight : Tight s D)
    (big : 2*(c+s) < charge (price c s false) D) :
    ∃ p q : ℕ, D = {p,q} ∧ 1 ≤ p ∧ p ≤ q ∧ q < s ∧ s < 2*p ∧ 3*s < 4*q+2 := by
  have two := minimum_two sc pos big
  have small := other_small tight two pos
  have same : charge (price c s false) D = charge raw D := by
    apply price_eq
    intro i hi
    simp [price,not_le_of_gt (small i hi)]
  rw [same] at big
  have cnt : D.card = 2 := by
    by_contra ne
    have := three_bound pos tight (by omega)
    omega
  obtain ⟨p,R,e,lo⟩ := min_item (B:=D) (by omega)
  rw [e,Multiset.card_cons] at cnt
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have pp := pos p (by rw [e];simp)
  have pq := lo q (by rw [e];simp)
  have qs := small q (by rw [e];simp)
  rw [raw_total,e,Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_cons,
    Multiset.card_singleton] at big
  exact ⟨p,q,e,pp,pq,qs,by omega,by omega⟩

lemma cost_small {v : ℕ} (sv : v < s) : price c s true v ≤ 3*s := by
  simp only [price,if_neg (not_le_of_gt sv),true_and,raw]
  split <;> omega

lemma second_many {g : ℕ} {R : Bag} (sc : 2*s ≤ c) (pg : 1 ≤ g)
    (pos : Pos R) (large : s ≤ 2*g+1) (gs : g < s)
    (tight : Tight s (g ::ₘ R)) (many : 3 ≤ R.card) :
    charge (price c s true) (g ::ₘ R) ≤ 2*(c+s) := by
  obtain ⟨y,T,e,lo⟩ := min_item (B:=R) (by omega)
  have py := pos y (by rw [e];simp)
  have tx := tight y (g ::ₘ T) (by rw [e,Multiset.cons_swap])
  rw [Multiset.sum_cons] at tx
  rw [e,Multiset.card_cons] at many
  have tc := card_cost (B:=T) (a:=y) (fun i hi => lo i (by rw [e]; simp [hi]))
  have extra : 2*y+T.card ≤ T.sum+2 := by
    nlinarith [Nat.mul_le_mul_left (y-1) (show 2 ≤ T.card by omega),show y-1+1=y by omega]
  have very (i) (hi : i ∈ R) : 2*i+1 < s := by
    obtain ⟨V,hv⟩ := Multiset.exists_cons_of_mem hi
    have c3 : 3 ≤ R.card := by rw [e,Multiset.card_cons];omega
    rw [hv,Multiset.card_cons] at c3
    obtain ⟨j,U,eu,_⟩ := min_item (B:=V) (by omega)
    have juu : g ::ₘ R = j ::ₘ g ::ₘ i ::ₘ U := by
      rw [hv,eu,Multiset.cons_swap i j,Multiset.cons_swap g j]
    have w := tight j _ juu
    simp only [Multiset.sum_cons] at w
    rw [eu,Multiset.card_cons] at c3
    have po : Pos U := by
      rw [hv,eu,pos_cons,pos_cons] at pos
      exact pos.2.2
    have := po.le
    omega
  have rawr : charge (price c s true) R = charge raw R := by
    apply price_eq
    intro i hi
    have := very i hi
    rw [price,if_neg (by omega),if_neg (by omega)]
  rw [charge_cons,rawr,raw_total,e,Multiset.sum_cons,Multiset.card_cons,
    price,if_neg (not_le_of_gt gs),if_pos ⟨rfl,large⟩,if_neg (by omega : s ≠ 3)]
  omega

lemma second_triple (sc : 2*s ≤ c) (pos : Pos D) (tight : Tight s D)
    (big : 2*(c+s) < charge (price c s true) D) :
    ∃ g x y : ℕ, D = {g,x,y} ∧ 1 ≤ y ∧ y ≤ x ∧ g < s ∧
      s ≤ 2*g+1 ∧ g+x < s ∧ x+y < s ∧ 3*s < 8*x+4 := by
  have two := minimum_two sc pos big
  have small := other_small tight two pos
  have three : 3 ≤ D.card := by
    by_contra! h
    obtain ⟨i,T,e,_⟩ := min_item (B:=D) (by omega)
    rw [e,Multiset.card_cons] at h two
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
    have h₁ := cost_small (c:=c) (small i (by rw [e];simp))
    have h₂ := cost_small (c:=c) (small j (by rw [e];simp))
    have eq : D = i ::ₘ j ::ₘ 0 := e
    rw [eq,charge_cons,charge_cons,map_zero] at big
    omega
  have ex : ∃ g ∈ D, s ≤ 2*g+1 := by
    by_contra! h
    have rawd : charge (price c s true) D = charge raw D := by
      apply price_eq
      intro i hi
      rw [price,if_neg (not_le_of_gt (small i hi)),if_neg (by have := h i hi;omega)]
    rw [rawd] at big
    have := three_bound pos tight three
    omega
  obtain ⟨g,hg,lg⟩ := ex
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hg
  have gs := small g hg
  have pg := pos g hg
  have pr : Pos R := (pos_cons.mp (e ▸ pos : Pos (g ::ₘ R))).2
  have card : R.card = 2 := by
    rw [e,Multiset.card_cons] at three
    by_contra ne
    rw [e] at big tight
    have := second_many sc pg pr lg gs tight (by omega)
    omega
  obtain ⟨y,T,ey,lo⟩ := min_item (B:=R) (by omega)
  rw [ey,Multiset.card_cons] at card
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
  have py := pr y (by rw [ey];simp)
  have yx := lo x (by rw [ey];simp)
  have xy := tight g _ e
  rw [ey,Multiset.sum_cons,Multiset.sum_singleton] at xy
  have gx := tight y (g ::ₘ {x}) (by rw [e,ey,Multiset.cons_swap])
  rw [Multiset.sum_cons,Multiset.sum_singleton] at gx
  have eq : D = g ::ₘ x ::ₘ y ::ₘ 0 := by
    rw [e,ey]; change g ::ₘ y ::ₘ x ::ₘ 0 = _; rw [Multiset.cons_swap y x]
  refine ⟨g,x,y,eq,py,yx,gs,lg,gx,by omega,?_⟩
  by_cases hi : s ≤ 2*x+1
  · omega
  rw [eq,charge_cons,charge_cons,charge_cons,map_zero] at big
  have g3 := cost_small (c:=c) gs
  have ex : price c s true x = 4*x+2 := by
    rw [price,if_neg (by omega),if_neg (by omega),raw]
  have ey : price c s true y = 4*y+2 := by
    rw [price,if_neg (by omega),if_neg (by omega),raw]
  omega

end Savings
end Mod_Donors

-- ==================== Trade.lean ====================
section Mod_Trade
/-!
Re-pair a two-item row and a three-item row, then trade the spare
item with a short-savings row. Liuning Peng with OpenAI Codex,
following @Alex-Bouchet's parent note 3262445.
-/
open Finset
namespace Savings
variable {c s p q g x y : ℕ} {B D E : Bag} {P : Pool}

lemma fit_pair (pa : 1 ≤ p) (pb : 1 ≤ q) (room : p+q+2+y ≤ c)
    (sufficient : s ≤ p+q) (pos : Pos D) (small : weight D ≤ y) :
    Legal c (({p,q} : Bag)+D) ∧ loss s (({p,q} : Bag)+D) = 0 := by
  have w : weight ({p,q} : Bag) = p+q+2 := by simp [weight]
  refine ⟨⟨pos_add.mpr ⟨?_,pos⟩,by rw [weight_add,w];omega⟩,?_⟩
  · simp [Pos]; omega
  · simp [loss]; omega

lemma two_trade (sc : 2*s ≤ c) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (hd : ({p,q} : Bag) ∈ P) (he : ({g,x,y} : Bag) ∈ P)
    (ne : B ≠ ({g,x,y} : Bag))
    (pp : 1 ≤ p) (pq : p ≤ q) (qs : q < s) (sp : s < 2*p) (sq : 3*s < 4*q+2)
    (py : 1 ≤ y) (yx : y ≤ x) (gs : g < s) (lg : s ≤ 2*g+1)
    (gx : g+x < s) (xy : x+y < s) (sx : 3*s < 8*x+4) : False := by
  have pg : 1 ≤ g := by omega
  have qx : s ≤ q+x := by omega
  have gp : s ≤ g+p := by omega
  have ysmall : y+1 ≤ c := by omega
  obtain ⟨Q,R,eq,wq,good,im⟩ := shorten (h.ok _ hb) bad sc py ysmall
  have pQ : Pos Q := (pos_add.mp (eq ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have out := fit_pair pg pp (by omega : g+p+2+y ≤ c) gp pQ wq
  have inn := fit_pair (show 1 ≤ q by omega) (show 1 ≤ x by omega)
    (by omega : q+x+2+y ≤ c) qx (D:=0) (by simp [Pos]) (by simp [weight])
  rw [add_zero] at inn
  let H : Bag := {p,q}
  let T : Bag := {g,x,y}
  have bh : B ≠ H := by
    intro b
    have big : H.sum = p+q := by simp [H]
    rw [b,big] at bad
    omega
  have bt : B ≠ T := ne
  have ht : H ≠ T := by intro e; have := congrArg Multiset.card e; simp [H,T] at this
  obtain ⟨F,hf⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨G,hg⟩ := Multiset.exists_cons_of_mem (show H ∈ F by
    rw [hf,Multiset.mem_cons] at hd; exact hd.resolve_left bh.symm)
  obtain ⟨W,hw⟩ := Multiset.exists_cons_of_mem (show T ∈ G by
    rw [hf,hg,Multiset.mem_cons,Multiset.mem_cons] at he
    exact (he.resolve_left bt.symm).resolve_left ht.symm)
  have pool : P = B ::ₘ H ::ₘ T ::ₘ W := by rw [hf,hg,hw]
  let U : Bag := ({g,p} : Bag)+Q
  let V : Bag := {q,x}
  let Z : Bag := y ::ₘ R
  have same : Z+(U+(V+W.sum)) = B+(H+(T+W.sum)) := by
    have hpair (a b : ℕ) : ({a,b} : Bag) = {a}+{b} := by rw [Multiset.singleton_add]; rfl
    have htri : T = ({g} : Bag)+({x}+{y}) := by rw [Multiset.singleton_add,Multiset.singleton_add];rfl
    rw [eq,htri]
    unfold Z U V H
    rw [← Multiset.singleton_add,hpair,hpair,hpair]
    ac_rfl
  have best := h.best (Z ::ₘ U ::ₘ V ::ₘ W)
    (by simp [pool]) (by simp only [pool,Multiset.sum_cons]; exact same)
    (by
      intro A ha
      simp only [Multiset.mem_cons] at ha
      rcases ha with rfl|rfl|rfl|ha
      · exact good
      · exact out.1
      · exact inn.1
      · exact h.ok _ (by rw [pool];simp [ha]))
  have cz : loss s U = 0 := out.2
  have cv : loss s V = 0 := inn.2
  rw [pool] at best
  have cst (A : Bag) (L : Pool) : cost s (A ::ₘ L) = loss s A + cost s L := by
    simp only [cost,Multiset.map_cons,Multiset.sum_cons]
  simp only [cst,cz,cv] at best
  change loss s Z < _ at im
  omega

end Savings
end Mod_Trade

-- ==================== Layers.lean ====================
section Mod_Layers
/-!
Layer scan for positive groups. Liuning Peng with OpenAI Codex, after
@Alex-Bouchet, Left to Solve parent note 3261366. The only external
mathematical premise is stated explicitly. It is a restricted version of
Chen, Fu, Wang and Zhou, Theorem 1.1, Taiwanese J. Math. 9 (2005).
https://doi.org/10.11650/twjm/1500407887
-/

open Finset
namespace PositiveBlocks

def row (l : ℕ) : Bag := ∑ i ∈ range l, ({i+1} : Bag)

def tri (l : ℕ) := (row l).sum

theorem tri_step (l : ℕ) : tri (l+1) = tri l + (l+1) := by
  simp [tri,row,sum_range_succ]

theorem tri_twice (l : ℕ) : 2*tri l = l*(l+1) := by
  induction l with
  | zero => simp [tri,row]
  | succ l ih => rw [tri_step]; nlinarith

theorem tri_le {l j : ℕ} (h : l ≤ j) : tri l ≤ tri j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [tri_step]; omega

theorem tri_low (l : ℕ) : 2*l ≤ tri l + 1 := by
  have e := tri_twice l
  rcases l with _|l
  · omega
  · rcases l with _|l
    · omega
    · nlinarith

theorem tri_big {l c : ℕ} (hw : 2*l < c) (large : c+2 ≤ tri l) :
    5 ≤ l ∧ 3*l ≤ tri l := by
  have e := tri_twice l
  have h : 5 ≤ l := by
    by_contra! bad
    have := Nat.mul_le_mul_right l bad
    nlinarith
  exact ⟨h,by nlinarith⟩

def little (l x : ℕ) : ℕ := if 0 < x ∧ x < l then 1 else 0

/-- Single layer realization. Zero demands denote empty pieces and are ignored
in the count of positive small demands. The other q pieces have sum c. -/
def OneLayer : Prop :=
  ∀ l c a b d e q : ℕ, 1 ≤ l → 2*l < c →
    tri l = a+b+d+e+c*q →
    little l a + little l b + little l d + little l e ≤ 1 →
    ∃ A B D E X : Bag, A.sum = a ∧ B.sum = b ∧ D.sum = d ∧ E.sum = e ∧
      (a=0 → A=0) ∧ (b=0 → B=0) ∧ (d=0 → D=0) ∧ (e=0 → E=0) ∧
      Pack c X ∧ row l = A+B+D+E+X

def Ready (l a b : ℕ) : Prop :=
  little l a + little l b ≤ 1 ∧
    (b ≠ 0 → a+b ≤ tri l ∧
      (0 < little l a + little l b → a+b+l ≤ tri l))

def need (c v : ℕ) := if v = 0 then 0 else c-v

lemma one_ready (l a : ℕ) : Ready l a 0 := by
  simp only [Ready,little]; split_ifs <;> omega

/-- If a short end conflicts with a short beginning, one full bin can be
split with the end. This produces two requests for the next layer. -/
lemma repair {l j c r : ℕ} (lj : l ≤ j) (h : 2*j < c)
    (big : c+2 ≤ tri l) (pr : 0 < r) (rl : r < l) :
    ∃ d e : ℕ, d+e = c+r ∧ l ≤ d ∧ l ≤ e ∧ d < c ∧ e < c ∧
      Ready j (need c d) (need c e) := by
  have ge := tri_le lj
  have high := (tri_big h (by omega)).2
  by_cases fit : 2*j ≤ c-r
  · refine ⟨c-j,j+r,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-(c-j)) = 0 := if_neg (by omega)
    have z2 : little j (c-(j+r)) = 0 := if_neg (by omega)
    rw [z1,z2]
    omega
  · refine ⟨l,c+r-l,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-l) = 0 := if_neg (by omega)
    have z2 : little j (c-(c+r-l)) = 1 := if_pos (by omega)
    rw [z1,z2]
    omega

lemma conflict {l a b c q r : ℕ} (go : Ready l a b)
    (eq : tri l = a+b+r+c*q) (bad : 1 < little l a + little l b + little l r) :
    0 < q ∧ 0 < r ∧ r < l ∧ c+2 ≤ tri l := by
  have h := tri_low l
  obtain ⟨ready,room⟩ := go
  have ca : little l a + little l b = 1 := by unfold little at *; split_ifs at * <;> omega
  have cr : 0 < r ∧ r < l := by unfold little at *; split_ifs at * <;> omega
  have ab : 0 < a+b := by unfold little at ca; split_ifs at ca <;> omega
  have pq : 0 < q := by
    by_contra! bh
    rw [show q=0 by omega,mul_zero] at eq
    by_cases bz : b=0
    · subst b
      unfold little at ca
      split_ifs at ca <;> omega
    · have := (room bz).2 (by omega)
      omega
  have le : c ≤ c*q := by simpa using Nat.mul_le_mul_left c pq
  exact ⟨pq,cr.1,cr.2,by omega⟩

def Pending (c a : ℕ) (X : Bag) : Prop :=
  (a=0 ∧ X=0) ∨ (0 < a ∧ 0 < X.sum ∧ X.sum + a = c)

lemma Pending.close {c a : ℕ} {X A : Bag} (hp : Pending c a X)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pack c (X+A) := by
  rcases hp with ⟨h,e⟩|⟨_,_,e⟩
  · rw [e,hz h,add_zero]; exact .empty
  · exact Pack.single (by rw [Multiset.sum_add,ha,e])

lemma Pending.start {c a : ℕ} {A : Bag} (ac : a < c)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pending c (need c a) A := by
  unfold need
  split
  next h => exact Or.inl ⟨rfl,hz h⟩
  next => exact Or.inr ⟨by omega,by omega,by omega⟩

def rows : List ℕ → Bag
  | [] => 0
  | l :: ls => row l + rows ls

lemma divisible {c : ℕ} {A B T : Bag} (h : c ∣ A.sum) (eq : A = B+T) (hb : Pack c B) :
    c ∣ T.sum := by
  rw [eq,Multiset.sum_add] at h
  exact (Nat.dvd_add_iff_right hb.divides).mpr h
end PositiveBlocks
end Mod_Layers

-- ==================== Scan.lean ====================
section Mod_Scan
/-!
The layer allocation scan of @Alex-Bouchet (Left to Solve, 3261366).
Lean implementation by Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

lemma pending_last {c a : ℕ} {X : Bag} (_pos : 0 < c) (hp : Pending c a X)
    (dv : c ∣ X.sum) : a = 0 ∧ X = 0 := by
  rcases hp with t|⟨ha,posX,he⟩
  · exact t
  · have := Nat.le_of_dvd posX dv
    omega

def Front (ls : List ℕ) (a b : ℕ) : Prop :=
  (ls = [] → b = 0) ∧ (∀ j tail, ls = j::tail → Ready j a b)

lemma Front.one (ls : List ℕ) (a : ℕ) : Front ls a 0 :=
  ⟨fun _ => rfl,fun _ _ _ => one_ready _ _⟩

lemma next_cut (c l a b : ℕ) (ls : List ℕ) (hc : 2*l < c)
    (ready : Ready l a b) (fit : a+b ≤ tri l)
    (ord : ∀ j ∈ ls, l ≤ j) (width : ∀ j ∈ ls, 2*j < c)
    (last : ls=[] → c ∣ (tri l - (a+b))) :
    ∃ d e q : ℕ, d < c ∧ e < c ∧
      tri l = a+b+d+e+c*q ∧
      little l a + little l b + little l d + little l e ≤ 1 ∧
      Front ls (need c d) (need c e) := by
  let w := tri l - (a+b)
  let r := w%c
  let q := w/c
  have rc : r < c := Nat.mod_lt _ (by omega)
  have eq : tri l = a+b+r+c*q := by
    have h : r+c*q = w := Nat.mod_add_div _ _
    have : w+(a+b) = tri l := Nat.sub_add_cancel fit
    omega
  by_cases ok : little l a + little l b + little l r ≤ 1
  · refine ⟨r,0,q,rc,by omega,by omega,?_,?_⟩
    · simpa [show little l 0 = 0 from if_neg (by omega)]
    · rw [show need c 0 = 0 by simp [need]]
      exact Front.one _ _
  · obtain ⟨pq,pr,rl,big⟩ := conflict ready eq (by omega)
    cases ls with
    | nil =>
      have zero : r = 0 := Nat.mod_eq_zero_of_dvd (last rfl)
      omega
    | cons j tail =>
      have lj := ord j (by simp)
      have h := width j (by simp)
      obtain ⟨d,e,de,dl,el,dc,ec,follow⟩ := repair lj h big pr rl
      refine ⟨d,e,q-1,dc,ec,?_,?_,?_⟩
      · have m : c*q = c*(q-1)+c := by rw [← Nat.mul_succ, show (q-1).succ = q by omega]
        omega
      · rw [show little l d = 0 from if_neg (by omega),show little l e = 0 from if_neg (by omega)]
        have := ready.1
        omega
      · exact ⟨by simp,fun k xs he => by cases he; exact follow⟩

set_option maxHeartbeats 1600000 in
theorem scan (single : OneLayer) {c : ℕ} (pos : 0 < c)
    (ls : List ℕ) (a b : ℕ) (X Y : Bag)
    (sort : ls.Pairwise (· ≤ ·)) (width : ∀ j ∈ ls, 1 ≤ j ∧ 2*j < c)
    (left : Pending c a X) (right : Pending c b Y) (front : Front ls a b)
    (dv : c ∣ (X+Y+rows ls).sum) : Pack c (X+Y+rows ls) := by
  induction ls generalizing a b X Y with
  | nil =>
    have by0 := front.1 rfl
    have ey : Y = 0 := by rcases right with e|e; exact e.2; omega
    rw [ey,rows,add_zero,add_zero] at dv ⊢
    rw [(pending_last pos left dv).2]
    exact Pack.empty
  | cons l tail ih =>
    obtain ⟨ord,st⟩ := List.pairwise_cons.mp sort
    have ⟨pl,lc⟩ := width l (by simp)
    have rest (j) (hj : j ∈ tail) := width j (List.mem_cons_of_mem _ hj)
    have rd := front.2 l tail rfl
    rw [rows] at dv ⊢
    by_cases fit : a+b ≤ tri l
    · have last : tail = [] → c ∣ (tri l - (a+b)) := by
        intro e
        have zero : c ∣ X.sum+a := by
          rcases left with ⟨u,v⟩|⟨_,_,w⟩
          · simp [u,v]
          · rw [w]
        have zero' : c ∣ Y.sum+b := by
          rcases right with ⟨u,v⟩|⟨_,_,w⟩
          · simp [u,v]
          · rw [w]
        rw [e,rows,add_zero,Multiset.sum_add,Multiset.sum_add] at dv
        apply (Nat.dvd_add_iff_right (dvd_add zero zero')).mpr
        rw [show X.sum+a+(Y.sum+b)+(tri l-(a+b)) = X.sum+Y.sum+(row l).sum by unfold tri at *; omega]
        exact dv
      obtain ⟨d,e,q,dc,ec,eq,lim,next⟩ := next_cut c l a b tail lc rd fit ord
        (fun j hj => (rest j hj).2) last
      obtain ⟨A,B,D,E,Z,ea,eb,ed,ee,za,zb,zd,ze,pack,re⟩ :=
        single l c a b d e q pl lc eq lim
      have done := ((left.close ea za).add (right.close eb zb)).add pack
      have perm : X+Y+(row l+rows tail) = (X+A+(Y+B)+Z)+(D+E+rows tail) := by
        rw [re]; ac_rfl
      rw [perm]
      exact done.add (ih _ _ D E st rest (Pending.start dc ed zd) (Pending.start ec ee ze)
        next (divisible dv perm done))
    · have bz : b = 0 := by
        by_contra bad
        exact fit (rd.2 bad).1
      have ey : Y = 0 := by rcases right with e|e; exact e.2; omega
      have next : Pending c (a-tri l) (X+row l) := by
        right
        have lt : tri l < a := by omega
        rcases left with ⟨e,_⟩|⟨_,px,e⟩
        · omega
        rw [Multiset.sum_add]
        change _ ∧ 0 < X.sum + tri l ∧ X.sum + tri l + _ = _
        omega
      have eq : X+Y+(row l+rows tail) = (X+row l)+0+rows tail := by rw [ey,add_zero,add_zero,add_assoc]
      rw [eq] at dv ⊢
      exact ih _ 0 _ 0 st rest next (Or.inl ⟨rfl,rfl⟩) (Front.one _ _) dv
end PositiveBlocks
end Mod_Scan

-- ==================== Fill.lean ====================
section Mod_Fill
/-!
Integer completion by the values zero, one and two.
Liuning Peng with OpenAI Codex. The count and block definitions are from @SkylerIreland
in the Left to Solve statement finance-monotone-count-vector-blocks.
-/
open Finset
-- countMultiset and IsBlock are imported from OMAReductions.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1

namespace Fill
open OMA.S_finance_monotone_count_vector_blocks

lemma interpolate {α : Type} (s : Finset α) (l u : α → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, l i ≤ u i) (lo : (∑ i ∈ s, l i) ≤ n) (hi : n ≤ ∑ i ∈ s, u i) :
    ∃ f : α → ℕ, (∀ i ∈ s, l i ≤ f i ∧ f i ≤ u i) ∧ ∑ i ∈ s, f i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨l,by simp,by simp at hi; simp [hi]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at lo hi
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have hl := h a (mem_insert_self _ _)
    have le := sum_le_sum hs
    let k := max (∑ i ∈ s, l i) (n-u a)
    have hk : k ≤ ∑ i ∈ s, u i := by dsimp [k]; omega
    obtain ⟨f,hf,he⟩ := ih k hs (le_max_left _ _) hk
    refine ⟨fun i => if i = a then n-k else f i,?_,?_⟩
    · intro i hi
      dsimp only
      rcases mem_insert.mp hi with rfl|hi
      · rw [if_pos rfl]; dsimp [k]; omega
      · rw [if_neg (show i ≠ a by rintro rfl; contradiction)]
        exact hf i hi
    · rw [sum_insert ha, if_pos rfl]
      have g : (∑ i ∈ s, if i = a then n-k else f i) = ∑ i ∈ s, f i :=
        sum_congr rfl fun i hi => if_neg (by rintro rfl; contradiction)
      rw [g,he]; dsimp [k]; omega

lemma distribute {m y0 y1 y2 : ℕ} (N W : Fin m → ℕ)
    (mass : (∑ i, N i) = y0 + y1 + y2)
    (wt : (∑ i, W i) = y1 + 2*y2)
    (cap : ∀ i, W i ≤ 2*N i)
    (zeros : (∑ i, (N i - W i)) ≤ y0)
    (odd : (∑ i, W i % 2) ≤ y1) :
    ∃ a b d : Fin m → ℕ, (∀ i, a i+b i+d i = N i ∧ b i+2*d i = W i) ∧
        (∑ i, a i) = y0 ∧ (∑ i, b i) = y1 ∧ (∑ i, d i) = y2 := by
  have lo : (∑ i, (W i - N i)) ≤ y2 := by
    have eq : (∑ i, (W i - N i)) + (∑ i, N i) = (∑ i, (N i-W i)) + ∑ i, W i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  have hi : y2 ≤ ∑ i, W i / 2 := by
    have eq : (∑ i, W i % 2) + 2 * (∑ i, W i / 2) = ∑ i, W i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  obtain ⟨d,hd,ed⟩ := interpolate univ (fun i => W i - N i) (fun i => W i / 2) y2
    (fun i _ => by have := cap i; omega) lo hi
  let b := fun i => W i - 2*d i
  let a := fun i => N i - (b i + d i)
  have eq (i) : a i + b i + d i = N i ∧ b i + 2*d i = W i := by
    have hi := hd i (mem_univ _)
    dsimp [a,b]; omega
  have ea := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).1)
  have eb := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2)
  simp only [sum_add_distrib,← mul_sum] at ea eb
  rw [show univ.sum N = _ from mass] at ea
  rw [show univ.sum W = _ from wt] at eb
  exact ⟨a,b,d,eq,by omega,by omega,ed⟩

def low (a b d : ℕ) : Multiset ℕ :=
  Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate d 2

lemma pool {m : ℕ} (a : Fin m → ℕ) (v : ℕ) :
    ∑ i, Multiset.replicate (a i) v = Multiset.replicate (∑ i, a i) v := by
  let f : ℕ →+ Multiset ℕ :=
    { toFun := fun k => Multiset.replicate k v
      map_zero' := by simp
      map_add' := fun _ _ => Multiset.replicate_add _ _ _ }
  exact (map_sum f a univ).symm

lemma finish {m n K c y0 y1 y2 : ℕ} {H : Multiset ℕ} {y : ℕ → ℕ}
    (tags : Fin m → Multiset ℕ) (ht : ∑ i, tags i = H)
    (bag : low y0 y1 y2 + H = countMultiset K y)
    (hc : ∀ i, (tags i).card ≤ n) (hs : ∀ i, (tags i).sum ≤ c)
    (mass : y0+y1+y2+H.card = n*m) (wt : y1+2*y2+H.sum = c*m)
    (cap : ∀ i, c - (tags i).sum ≤ 2*(n-(tags i).card))
    (zeros : (∑ i, ((n-(tags i).card) - (c-(tags i).sum))) ≤ y0)
    (odd : (∑ i, (c-(tags i).sum)%2) ≤ y1) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  let N := fun i => n-(tags i).card
  let W := fun i => c-(tags i).sum
  have hn : (∑ i, N i) + H.card = n*m := by
    rw [← ht,Multiset.card_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (hc i)
      _ = _ := by simp [mul_comm]
  have hw : (∑ i, W i) + H.sum = c*m := by
    rw [← ht,Multiset.sum_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, c := sum_congr rfl fun i _ => Nat.sub_add_cancel (hs i)
      _ = _ := by simp [mul_comm]
  obtain ⟨a,b,d,eq,ea,eb,ed⟩ := distribute N W (hn.trans mass.symm |> Nat.add_right_cancel)
    (hw.trans wt.symm |> Nat.add_right_cancel) cap zeros odd
  let B := fun i => low (a i) (b i) (d i) + tags i
  have cover : ∑ i, B i = countMultiset K y := by
    simp only [B,low,sum_add_distrib,pool,ht,ea,eb,ed]
    exact bag
  refine ⟨B,fun i => ⟨?_,?_,?_⟩,cover⟩
  · simp only [B,low,Multiset.card_add,Multiset.card_replicate,(eq i).1]
    exact Nat.sub_add_cancel (hc i)
  · intro v hv
    have h : v ∈ countMultiset K y := by
      rw [← cover]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨x,hx,he⟩ := Multiset.mem_sum.mp h
    rw [(Multiset.mem_replicate.mp he).2]
    exact Nat.le_of_lt_succ (mem_range.mp hx)
  · have h := (eq i).2
    dsimp [W] at h
    have := hs i
    simp [B,low,Multiset.sum_replicate,smul_eq_mul]
    omega

lemma deal {m : ℕ} (H : Multiset ℕ) (hm : H.card ≤ m) :
    ∃ t : Fin m → Multiset ℕ, (∑ i, t i) = H ∧
      (∀ i, t i = 0 ∨ ∃ v ∈ H, t i = {v}) ∧
      (H.card = m → ∀ i, (t i).card = 1) := by
  induction m generalizing H with
  | zero =>
    have hz : H = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => 0,by simp [hz],fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    induction H using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,fun _ => Or.inl rfl,by simp⟩
    | cons v S _ =>
      rw [Multiset.card_cons] at hm
      obtain ⟨t,e,w,full⟩ := ih S (by omega)
      let u : Fin (m+1) → Multiset ℕ := Fin.cons {v} t
      refine ⟨u,?_,?_,?_⟩
      · rw [Fin.sum_univ_succ]; simp [u,e,Multiset.singleton_add]
      · intro i
        refine Fin.cases (Or.inr ⟨v,by simp,by simp [u]⟩) (fun j => ?_) i
        simp only [u,Fin.cons_succ]
        rcases w j with h|⟨x,hx,ex⟩
        · exact Or.inl h
        · exact Or.inr ⟨x,by simp [hx],ex⟩
      · intro he i
        rw [Multiset.card_cons] at he
        refine Fin.cases (by simp [u]) (fun j => ?_) i
        simpa [u] using full (by omega) j
end Fill
end Mod_Fill

-- ==================== Padding.lean ====================
section Mod_Padding
/-!
Moving between positive partitions and Denewade's exact multiplicities.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

variable {n K m c : ℕ}

lemma split (K : ℕ) (y : ℕ → ℕ) :
    countMultiset K y = band K y + Multiset.replicate (y 0) 0 := by
  rw [countMultiset,sum_range_succ']; rfl

lemma mass_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).card + y 0 = ∑ i ∈ range (K+1), y i := by
  simp only [band,Multiset.card_sum,Multiset.card_replicate,sum_range_succ' y]

lemma weight_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).sum = ∑ i ∈ range (K+1), i*y i := by
  rw [sum_range_succ']
  simp only [zero_mul, add_zero,band,Multiset.sum_sum,Multiset.sum_replicate,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma band_mem {v : ℕ} {y : ℕ → ℕ} (h : v ∈ band K y) : 1 ≤ v ∧ v ≤ K := by
  obtain ⟨i,hi,e⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp e).2
  omega

lemma row_length (s : Bag) (hs : ∀ v ∈ s, 1 ≤ v) :
    s.card ≤ s.sum ∧ 2*s.card ≤ s.sum + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v s ih =>
    have h := hs v (by simp)
    have e := ih (fun i hi => hs i (by simp [hi]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma band_ones (hK : 1 ≤ K) (y : ℕ → ℕ) : (band K y).count 1 = y 1 := by
  let L : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.count 1
      map_zero' := by simp
      map_add' := by intros; simp }
  have rep (i) : L (Multiset.replicate (y (i+1)) (i+1)) =
      if i+1 = 1 then y (i+1) else 0 := Multiset.count_replicate 1 (i+1) _
  change L (band K y) = _
  simp only [band,map_sum,rep,Nat.succ.injEq,sum_ite_eq',mem_range,if_pos (show 0 < K from hK)]

theorem complete (h : All c) (hK : 1 ≤ K) (hk : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : c ≤ n ∨ c + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (weight_total K y).trans wt
  obtain ⟨f,hf,ef⟩ := (h.small hk y down (dvd_of_mul_right_eq m w.symm)).index (by omega) w
  have entry (i) (v) (hv : v ∈ f i) : 1 ≤ v ∧ v ≤ K := by
    apply band_mem (y:=y)
    rw [← ef]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
  have size (i) : (f i).card ≤ n := by
    have e := row_length (f i) (fun v hv => (entry i v hv).1)
    have hle : f i ≤ band K y := by
      rw [← ef]
      exact single_le_sum (f:=f) (fun _ _ => Multiset.zero_le _) (mem_univ i)
    have h1 := Multiset.count_le_of_le 1 hle
    rw [band_ones hK] at h1
    have := hf i
    omega
  let z := fun i => n-(f i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← ef,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass
    omega
  refine ⟨fun i => f i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with h|h
    · exact (entry i v h).2
    · have := (Multiset.mem_replicate.mp h).2
      omega
  · simp [Multiset.sum_replicate,hf]
  · rw [sum_add_distrib,ef,Fill.pool,total,split]

theorem powers_of_two (j : ℕ) (hK : 1 ≤ K) (hk : K ≤ 2^j) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = 2^j*m)
    (room : 2^j ≤ n ∨ 2^j + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K (2^j) (B i)) ∧
      ∑ i, B i = countMultiset K y := complete (dyadic j) hK hk y hy mass wt room

end PositiveBlocks
end Mod_Padding

-- ==================== OddCore.lean ====================
section Mod_OddCore
/-!
The odd target reduction is reversible for the whole c ≤ n subproblem.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

def LongRows : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
    ∑ v ∈ range (K+1), y v = n*m →
    ∑ v ∈ range (K+1), v*y v = c*m →
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y

def strip : Bag →+ Bag :=
  { toFun := Multiset.filter (fun v => 0 < v)
    map_zero' := by simp
    map_add' := by intros; simp }

lemma strip_sum (s : Bag) : (strip s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add,map_add,Multiset.sum_add,Multiset.sum_add,ih]
    have e : strip {i} = if 0 < i then {i} else 0 := by
      change Multiset.filter (fun j => 0 < j) (i ::ₘ 0) = _
      rw [Multiset.filter_cons]; simp
    rw [e]
    cases i <;> simp

lemma strip_keep (s : Bag) (h : ∀ v ∈ s, 0 < v) : strip s = s := by
  change Multiset.filter _ _ = _
  exact Multiset.filter_eq_self.mpr h

theorem long_iff_odd : LongRows ↔ ∀ d : ℕ, Core (2*d+1) := by
  rw [core_equiv]
  constructor
  · intro h c hc y hy hd
    obtain ⟨m,hm⟩ := hd
    by_cases mz : m = 0
    · have e := (row_length (band c y) (fun v hv => (band_mem hv).1)).1
      rw [mz,mul_zero] at hm
      rw [Multiset.card_eq_zero.mp (show (band c y).card = 0 by omega)]
      exact Pack.empty
    let n := (band c y).card + y 1 + c + 2
    let z (i : ℕ) := if i = 0 then n*m - (band c y).card else y i
    have zy (i) (hi : 0 < i) : z i = y i := if_neg hi.ne'
    have band_eq : band c z = band c y := by
      unfold band; exact sum_congr rfl fun i _ => by rw [zy _ (by omega)]
    have big : (band c y).card + y 1 ≤ n*m := by
      have le : n ≤ n*m := by simpa using Nat.mul_le_mul_left n (show 1 ≤ m by omega)
      dsimp [n] at *; omega
    have down (i) (hi : i < c) : z (i+1) ≤ z i := by
      rw [zy _ (by omega)]
      by_cases eq : i = 0
      · subst i; simp [z]; omega
      rw [zy i (by omega)]
      exact hy i (i+1) (by omega) (by omega) hi
    have mass : ∑ i ∈ range (c+1), z i = n*m := by
      rw [← mass_total,band_eq]
      have e : z 0 = n*m-(band c y).card := by simp [z]
      omega
    have wt : ∑ i ∈ range (c+1), i*z i = c*m := by rw [← weight_total,band_eq,hm]
    obtain ⟨B,hB,hcov⟩ := h n c m c (by dsimp [n]; omega) hc (by omega) le_rfl
      (by dsimp [n]; omega) z down mass wt
    have pack : Pack c (∑ i, strip (B i)) := by
      exact Pack.batch _ _ fun i _ => Pack.single ((strip_sum _).trans (hB i).2.2)
    have rem : strip (Multiset.replicate (z 0) 0) = 0 := by
      change Multiset.filter (fun v : ℕ => 0 < v) (Multiset.replicate (z 0) 0) = 0
      simp [Multiset.mem_replicate]
    rw [← map_sum,hcov,split,band_eq,map_add,rem,add_zero,strip_keep _ (fun _ h => (band_mem h).1)] at pack
    exact pack
  · intro h n K m c _ hK _ hk hn y hy mass wt
    exact complete (h c (by omega)) hK hk y (fun v _ hv => hy v hv) mass wt (.inl hn)

end PositiveBlocks
end Mod_OddCore

-- ==================== CombineLayers.lean ====================
section Mod_CombineLayers
/-!
A conditional proof of the c ≤ n branch of Denewade 2.27 via a
prescribed-sums theorem for a set, with the premise made explicit.
Liuning Peng with OpenAI Codex. See Layers for the original sources.
-/
open Finset
namespace PositiveBlocks

theorem rows_append (S T : List ℕ) : rows (S++T) = rows S + rows T := by
  induction S with
  | nil => simp [rows]
  | cons l S ih => simp [rows,ih,add_assoc]

theorem rows_copies (l j : ℕ) : rows (List.replicate j l) = j • row l := by
  induction j with
  | zero => simp [rows]
  | succ j ih => rw [List.replicate_succ,rows,ih,succ_nsmul,add_comm]

lemma next_band (k : ℕ) (y : ℕ → ℕ) (hy : Down (k+1) y) :
    band (k+1) y = band k (fun v => y v - y (k+1)) + y (k+1) • row (k+1) := by
  have dist (a b : ℕ) : a • (∑ i ∈ range b, ({i+1} : Bag)) =
      ∑ i ∈ range b, a • ({i+1} : Bag) := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ,sum_range_succ (fun i => a • ({i+1} : Bag)),nsmul_add,ih]
  unfold band row
  rw [sum_range_succ,sum_range_succ (fun i => ({i+1} : Bag)),nsmul_add,dist,
    ← add_assoc,Multiset.nsmul_singleton]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := hy (i+1) (k+1) (by omega) (by have := mem_range.mp hi; omega) le_rfl
  rw [Multiset.nsmul_singleton,← Multiset.replicate_add,Nat.sub_add_cancel le]

theorem layers (k : ℕ) (y : ℕ → ℕ) (hy : Down k y) :
    ∃ ls : List ℕ, rows ls = band k y ∧ ls.Pairwise (· ≤ ·) ∧
      ∀ j ∈ ls, 1 ≤ j ∧ j ≤ k := by
  induction k generalizing y with
  | zero => exact ⟨[],by simp [band,rows],by simp,by simp⟩
  | succ k ih =>
    have down : Down k (fun v => y v - y (k+1)) :=
      fun i j pi ij jk => Nat.sub_le_sub_right (hy i j pi ij (by omega)) _
    obtain ⟨ls,e,ord,h⟩ := ih _ down
    let tail := List.replicate (y (k+1)) (k+1)
    have top (v) (hv : v ∈ tail) : v = k+1 := (List.mem_replicate.mp hv).2
    refine ⟨ls++tail,?_,?_,?_⟩
    · rw [rows_append,e,rows_copies,next_band k y hy]
    · rw [List.pairwise_append]
      refine ⟨ord,?_,?_⟩
      · have rep (a : ℕ) : (List.replicate a (k+1)).Pairwise (· ≤ ·) := by
          induction a with
          | zero => simp
          | succ a ih =>
            rw [List.replicate_succ,List.pairwise_cons]
            exact ⟨fun i hi => by have := (List.mem_replicate.mp hi).2; omega,ih⟩
        exact rep _
      · intro i hi j hj
        rw [top j hj]; exact le_trans (h i hi).2 (by omega)
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact ⟨(h i hi).1,(h i hi).2.trans (by omega)⟩
      · rw [top i hi]; omega

theorem odd_layers (h : OneLayer) (d : ℕ) : Core (2*d+1) := by
  intro k hk y hy dv
  obtain ⟨ls,e,sort,le⟩ := layers k y hy
  rw [← e] at dv ⊢
  have b : ∀ j ∈ ls, 1 ≤ j ∧ 2*j < 2*d+1 := by
    intro j hj
    have := le j hj
    omega
  have s := scan h (by omega : 0 < 2*d+1) ls 0 0 0 0 sort b
    (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (Front.one _ _) (by simpa using dv)
  simpa using s

theorem long_rows_of_one_layer (h : OneLayer) : LongRows :=
  long_iff_odd.mpr (odd_layers h)

end PositiveBlocks
end Mod_CombineLayers

-- ==================== NoLoss.lean ====================
section Mod_NoLoss
/-!
Both prices dominate the raw charge on every monotone inventory.
Consequently a minimum-loss grouping has zero loss.
Liuning Peng with OpenAI Codex after @Alex-Bouchet notes 3261370 and 3262445.
-/
namespace Savings
open Finset PositiveBlocks
variable {c s K : ℕ} {D B : Bag} {P : Pool}

lemma price_all (ps : 1 ≤ s) (kc : K < c) {y : ℕ → ℕ} (hy : Down K y) (u : Bool) :
    charge raw (band K y) ≤ charge (price c s u) (band K y) := by
  have one (f : ℕ → ℕ) (j : ℕ) : charge f (row j) = ∑ i ∈ range j, f (i+1) := by
    rw [row,map_sum]
    apply sum_congr rfl
    intro i _
    change (({i+1} : Bag).map f).sum = _
    simp
  obtain ⟨ls,e,sort,h⟩ := layers K y hy
  rw [← e]
  clear e sort
  induction ls with
  | nil => simp [rows]
  | cons l ls ih =>
    have lc := (h l (by simp)).2.trans_lt kc
    rw [rows,map_add,map_add,one,one]
    exact Nat.add_le_add (price_range ps u l lc) (ih fun i hi => h i (by simp [hi]))

lemma excess (sc : 2*s ≤ c) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (u : Bool) (avg : 2*(c+s)*P.card ≤ charge (price c s u) P.sum) :
    ∃ A ∈ P, 2*(c+s) < charge (price c s u) A := by
  by_contra! no
  have strict := strict_bad (h.ok B hb).pos bad sc u
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hb
  have all (S : Pool) (le : ∀ A ∈ S, charge (price c s u) A ≤ 2*(c+s)) :
      charge (price c s u) S.sum ≤ 2*(c+s)*S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons X T ih =>
      have := le X (by simp)
      have := ih (fun A ha => le A (by simp [ha]))
      rw [Multiset.sum_cons,Multiset.card_cons,map_add,Nat.mul_succ]
      omega
  have rest := all R fun A ha => no A (by rw [e]; simp [ha])
  rw [e,Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ] at avg
  omega

theorem no_loss (sc : 2*s ≤ c) (h : Best c s P)
    (avg : ∀ u, 2*(c+s)*P.card ≤ charge (price c s u) P.sum) :
    ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  have tight (A) (ha : A ∈ P) : Tight s A :=
    fun _ _ e => no_single h hb bad sc (e ▸ ha)
  obtain ⟨D,hd,bigD⟩ := excess sc h hb bad false (avg false)
  obtain ⟨E,he,bigE⟩ := excess sc h hb bad true (avg true)
  have ne : B ≠ E := by
    intro eq
    rw [← eq] at bigE
    exact (not_lt_of_ge bigE.le) (strict_bad (h.ok B hb).pos bad sc true)
  obtain ⟨p,q,ed,pp,pq,qs,sp,sq⟩ := first_pair sc (h.ok _ hd).pos (tight D hd) bigD
  obtain ⟨g,x,y,ee,py,yx,gs,lg,gx,xy,sx⟩ := second_triple sc (h.ok _ he).pos (tight E he) bigE
  rw [ed] at hd
  rw [ee] at he ne
  exact two_trade sc h hb bad hd he ne pp pq qs sp sq py yx gs lg gx xy sx

end Savings
end Mod_NoLoss

-- ==================== Slots.lean ====================
section Mod_Slots
/-!
Free positions and endpoints with sorted displacements.
Liuning Peng with OpenAI Codex. Inspired by the prescribed-sums algorithm
of Chen, Fu, Wang and Zhou (Taiwanese J. Math. 2005, Theorem 1.1).
-/
open Finset
namespace PrescribedSums

def before (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card
def after (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (k ≤ ·)).card
def free (S : Finset ℕ) (k : ℕ) : ℕ := ((range k) \ S).card

lemma parts (S : Finset ℕ) (k : ℕ) : before S k + after S k = S.card := by
  simpa only [before,after,not_lt] using card_filter_add_card_filter_not (s:=S) (· < k)

lemma slots (S : Finset ℕ) (k : ℕ) : free S k + before S k = k := by
  have e : S.filter (· < k) = range k ∩ S := by ext; simp [and_comm]
  unfold before free
  rw [e,card_sdiff_add_card_inter,card_range]

lemma before_succ (S : Finset ℕ) (k : ℕ) :
    before S (k+1) = before S k + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have e : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
      ext i; simp [le_iff_lt_or_eq]; grind
    rw [before,e,card_insert_of_notMem (by simp),if_pos h,before]
  · have e : S.filter (· < k+1) = S.filter (· < k) := by
      ext i; simp; grind
    rw [before,e,if_neg h,before,add_zero]

lemma ext_after {S T : Finset ℕ} (h : ∀ k, after S k = after T k) : S = T := by
  ext k
  have a := before_succ S k
  have b := before_succ T k
  have hs := parts S k
  have ht := parts T k
  have hs' := parts S (k+1)
  have ht' := parts T (k+1)
  have := h k
  have := h (k+1)
  split_ifs at a b <;> first | tauto | omega

lemma free_mono (S : Finset ℕ) : Monotone (free S) := by
  intro i j ij
  exact card_le_card (sdiff_subset_sdiff (range_mono ij) (Subset.refl _))

lemma available (S : Finset ℕ) (i : ℕ) : ∃ k, i < free S (k+1) := by
  refine ⟨i+S.card,?_⟩
  have := slots S (i+S.card+1)
  have := parts S (i+S.card+1)
  omega

def slot (S : Finset ℕ) (i : ℕ) := Nat.find (available S i)

lemma slot_spec (S : Finset ℕ) (i : ℕ) :
    free S (slot S i) = i ∧ slot S i ∉ S ∧ free S (slot S i + 1) = i+1 := by
  have hi : i < free S (slot S i + 1) := Nat.find_spec (available S i)
  have le : free S (slot S i) ≤ i := by
    by_cases z : slot S i = 0
    · simp [z,free]
    · have v := Nat.find_min (available S i) (show slot S i - 1 < slot S i by omega)
      rw [Nat.sub_add_cancel (by omega)] at v
      omega
  have s := slots S (slot S i)
  have t := slots S (slot S i+1)
  rw [before_succ] at t
  split_ifs at t with ht
  · omega
  · exact ⟨by omega,ht,by omega⟩

lemma earlier (S : Finset ℕ) (i k : ℕ) :
    slot S i < k ↔ i + before S k < k := by
  have := slots S k
  constructor
  · intro lt
    have h := free_mono S (show slot S i + 1 ≤ k by omega)
    rw [(slot_spec S i).2.2] at h
    omega
  · intro h
    by_contra! bad
    have e := free_mono S bad
    rw [(slot_spec S i).1] at e
    omega

lemma slot_le (S : Finset ℕ) (i : ℕ) : slot S i ≤ i + S.card := by
  have := slots S (slot S i)
  have := parts S (slot S i)
  have := (slot_spec S i).1
  omega

lemma slot_strict (S : Finset ℕ) : StrictMono (slot S) := by
  intro i j ij
  rw [earlier]
  have := slots S (slot S j)
  have := (slot_spec S j).1
  omega

variable {a : ℕ}

def route (u : Fin a → ℕ) (S : Finset ℕ) :=
  univ.image fun i => slot S i.val + u i

def tailCount (u : Fin a → ℕ) (l : ℕ) := (univ.filter fun i => l ≤ u i).card

lemma start_strict {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    StrictMono (fun i : Fin a => slot S i.val + u i) := by
  intro i j lt
  exact Nat.add_lt_add_of_lt_of_le (slot_strict S lt) (hu lt.le)

lemma route_card {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    (route u S).card = a := by
  rw [route,card_image_of_injective _ (start_strict hu S).injective,card_univ,Fintype.card_fin]

lemma after_route {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l : ℕ) :
    after (route u S) l = tailCount (fun i => slot S i.val + u i) l := by
  rw [after,route,filter_image,card_image_of_injective _ (start_strict hu S).injective]
  rfl

lemma tail_le (u : Fin a → ℕ) (l : ℕ) : tailCount u l ≤ a := by
  simpa [tailCount] using card_filter_le (univ : Finset (Fin a)) (fun i => l ≤ u i)

lemma tail_iff {u : Fin a → ℕ} (hu : Monotone u) (l w : ℕ) (hw : w < a) :
    tailCount u l ≤ w ↔ u ⟨a-1-w,by omega⟩ < l := by
  let j : Fin a := ⟨a-1-w,by omega⟩
  change _ ↔ u j < l
  have h (k : ℕ) (hk : k ≤ a) :
      (univ.filter fun i : Fin a => k ≤ i.val).card = a-k := by
    by_cases kk : k = a
    · have e : (univ.filter fun i : Fin a => k ≤ i.val) = ∅ := by ext; simp; omega
      rw [e,card_empty]; omega
    have e : (univ.filter fun i : Fin a => k ≤ i.val) =
        (Finset.Ici (⟨k,by omega⟩ : Fin a)) := by
      ext; simp [Fin.le_def]
    rw [e,Fin.card_Ici]
  constructor
  · intro H
    by_contra! ge
    have le : a-j.val ≤ tailCount u l := by
      rw [← h _ j.isLt.le]
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ge.trans (hu (mem_filter.mp hi).2)⟩
    dsimp [j] at le; omega
  · intro H
    have le : tailCount u l ≤ a-(j.val+1) := by
      rw [← h _ j.isLt]
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! bad
      have := hu (show i ≤ j from Nat.le_of_lt_succ bad)
      have := (mem_filter.mp hi).2
      omega
    dsimp [j] at le; omega

end PrescribedSums
end Mod_Slots

-- ==================== Route.lean ====================
section Mod_Route
/-!
A cut formula for the tail counts of sorted displacements.
Liuning Peng with OpenAI Codex. See Slots for the source.
-/
open Finset
namespace PrescribedSums
variable {a b a' b' : ℕ}

/-- When all offsets are at least d, the cut can be taken at most l-d.
Using d=1 for the negative displacements makes the recursion well-founded. -/
lemma tail_cut {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l w d : ℕ)
    (lower : ∀ i, d ≤ u i) :
    after (route u S) l ≤ w ↔
    ∃ k, k ≤ l-d ∧ a + before S k ≤ w+k ∧ tailCount u (l+1-k) ≤ w := by
  rw [after_route hu]
  by_cases wide : a ≤ w
  · exact ⟨fun _ => ⟨0,Nat.zero_le _,by simp [before]; exact wide,(tail_le _ _).trans wide⟩,
      fun _ => (tail_le _ _).trans wide⟩
  have wa : w < a := by omega
  let j : Fin a := ⟨a-1-w,by omega⟩
  have ej : j.val = a-1-w := rfl
  rw [tail_iff (start_strict hu S).monotone l w wa]
  change slot S j.val + u j < l ↔ _
  constructor
  · intro e
    have dl := lower j
    have first := (earlier S j.val (slot S j.val + 1)).mp (Nat.lt_succ_self (slot S j.val))
    refine ⟨slot S j.val + 1,by omega,by omega,(tail_iff hu _ w wa).mpr ?_⟩
    change u j < _
    omega
  · rintro ⟨k,kl,bound,tails⟩
    have es := (earlier S j.val k).mpr (by omega)
    have eo : u j < l+1-k := (tail_iff hu _ w wa).mp tails
    omega

lemma route_compare {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (S T : Finset ℕ)
    (l extra d : ℕ) (lo : ∀ j, d ≤ v j)
    (step : ∀ k, k ≤ l-d → a + before S k ≤ b + before T k + extra)
    (raw : ∀ k, 1 ≤ k → tailCount u k ≤ tailCount v k + extra) :
    after (route u S) l ≤ after (route v T) l + extra := by
  obtain ⟨k,kl,hk,tk⟩ := (tail_cut hv T l _ d lo).mp le_rfl
  have := step k kl
  have := raw (l+1-k) (by omega)
  exact (tail_cut hu S l _ 0 (fun _ => Nat.zero_le _)).mpr ⟨k,by omega,by omega,by omega⟩

lemma route_local {u : Fin a → ℕ} (hu : Monotone u) (S T : Finset ℕ)
    (l d : ℕ) (lo : ∀ i, d ≤ u i)
    (step : ∀ k, k ≤ l-d → before S k = before T k) :
    after (route u S) l = after (route u T) l := by
  apply le_antisymm
  · exact route_compare hu hu S T l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)
  · exact route_compare hu hu T S l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)

theorem simultaneous {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (pos : ∀ j, 1 ≤ v j) :
    ∃ S T : Finset ℕ, S = route u T ∧ T = route v S := by
  let f := fun S => route u (route v S)
  have step (S T : Finset ℕ) (l : ℕ)
      (p : ∀ k, k < l → before S k = before T k) :
      after (f S) l = after (f T) l := by
    apply route_local hu _ _ l 0 (fun _ => Nat.zero_le _)
    intro k kl
    by_cases z : k = 0
    · simp [z,before]
    have eq := route_local hv S T k 1 pos (fun h hh => p h (by omega))
    have h1 := parts (route v S) k
    have h2 := parts (route v T) k
    rw [route_card hv] at h1 h2
    omega
  let seq : ℕ → Finset ℕ := fun n => (f^[n]) ∅
  have nxt (n) : seq (n+1) = f (seq n) := Function.iterate_succ_apply' f n _
  have card (n) : (seq (n+1)).card = a := by rw [nxt]; exact route_card hu _
  have stable (n : ℕ) : ∀ k ≤ n, after (seq (n+1)) k = after (seq (n+2)) k := by
    induction n with
    | zero =>
      intro k hk
      rw [show k = 0 by omega,nxt 0,nxt 1]
      exact step _ _ _ (fun i hi => by omega)
    | succ n ih =>
      intro k hk
      rw [nxt (n+1),nxt (n+2)]
      apply step
      intro i hi
      have e := ih i (by omega)
      have h1 := parts (seq (n+1)) i
      have h2 := parts (seq (n+2)) i
      rw [card] at h1 h2
      omega
  let M := a+b+∑ i, u i
  have bound (n k : ℕ) (big : M < k) : after (seq (n+1)) k = 0 := by
    rw [nxt]
    unfold after
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨x,hx⟩ := card_pos.mp p
    obtain ⟨e,le⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have bs := slot_le (route v (seq n)) i.val
    rw [route_card hv] at bs
    have us : u i ≤ ∑ j, u j := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold M at big
    omega
  refine ⟨seq (M+1),route v (seq (M+1)),?_,rfl⟩
  change seq (M+1) = f (seq (M+1))
  rw [← nxt]
  apply ext_after
  intro k
  rcases le_or_gt k M with h|h
  · exact stable M k h
  · rw [bound M k h,bound (M+1) k h]

end PrescribedSums
end Mod_Route

-- ==================== Response.lean ====================
section Mod_Response
/-!
Simultaneous comparison of the two endpoint profiles.
Liuning Peng with OpenAI Codex, building on the sorted-displacement
construction of Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset

structure Demands where
  a : ℕ
  b : ℕ
  u : Fin a → ℕ
  v : Fin b → ℕ
  hu : Monotone u
  hv : Monotone v
  pos : ∀ j, 1 ≤ v j

structure Matching (d : Demands) where
  S : Finset ℕ
  T : Finset ℕ
  up : S = route d.u T
  down : T = route d.v S

noncomputable def solve (d : Demands) : Matching d :=
  let h := simultaneous d.hu d.hv d.pos
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

variable {d e : Demands}

theorem Matching.sc (m : Matching d) : m.S.card = d.a := by rw [m.up,route_card d.hu]
theorem Matching.tc (m : Matching d) : m.T.card = d.b := by rw [m.down,route_card d.hv]

def Dominates (e d : Demands) : Prop :=
  d.a + d.b ≤ e.a+e.b ∧
  (∀ k, 1 ≤ k → tailCount d.u k ≤ tailCount e.u k) ∧
  ∀ k, 1 ≤ k → tailCount e.v k + (d.a+d.b) ≤ tailCount d.v k + (e.a+e.b)

theorem comparison (m : Matching d) (n : Matching e) (h : Dominates e d) (l : ℕ) :
    after m.S l ≤ after n.S l ∧
    after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
  obtain ⟨card,pos,neg⟩ := h
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have t : after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
      let extra := (e.a+e.b)-(d.a+d.b)
      have le : after n.T l ≤ after m.T l + extra := by
        rw [n.down,m.down]
        apply route_compare e.hv d.hv _ _ _ _ 1 d.pos
        · intro k kl
          by_cases zero : k = 0
          · rw [zero]
            simp only [before,Nat.not_lt_zero,filter_false,card_empty]
            have eq := neg 1 le_rfl
            have all (D : Demands) : tailCount D.v 1 = D.b := by
              simp [tailCount,D.pos]
            rw [all d,all e] at eq
            dsimp [extra]; omega
          have hy := (ih k (by omega)).1
          have x := parts m.S k
          have y := parts n.S k
          rw [m.sc] at x
          rw [n.sc] at y
          dsimp [extra]; omega
        · intro k hk
          have := neg k hk
          dsimp [extra]; omega
      dsimp [extra] at le
      omega
    refine ⟨?_,t⟩
    rw [m.up,n.up]
    apply route_compare d.hu e.hu _ _ _ 0 0 (fun _ => Nat.zero_le _)
    · intro k kl
      have cmp : after n.T k + (d.a+d.b) ≤ after m.T k + (e.a+e.b) := by
        rcases lt_or_eq_of_le (show k ≤ l by omega) with lt|eq
        · exact (ih k lt).2
        · exact eq.symm ▸ t
      have x := parts m.T k
      have y := parts n.T k
      rw [m.tc] at x
      rw [n.tc] at y
      omega
    · intro k hk
      exact pos k hk

end PrescribedSums
end Mod_Response

-- ==================== Demands.lean ====================
section Mod_Demands
/-!
Encoding prescribed sums above and below the central value 2D+1.
Liuning Peng with OpenAI Codex, following the two lists of displacements
in the construction of Chen, Fu, Wang and Zhou.
-/

open Finset
namespace PrescribedSums
abbrev Bag := Multiset ℕ

def listBag {a : ℕ} (f : Fin a → ℕ) : Bag := ∑ i, ({f i} : Bag)

lemma list_mem {a : ℕ} {f : Fin a → ℕ} {v : ℕ} :
    v ∈ listBag f ↔ ∃ i, f i = v := by simp [listBag,Multiset.mem_sum,eq_comm]

lemma list_size {a : ℕ} (f : Fin a → ℕ) : (listBag f).card = a := by
  simp [listBag,Multiset.card_sum]

lemma list_sorted (A : Bag) : ∃ a, ∃ f : Fin a → ℕ, Monotone f ∧ listBag f = A := by
  let l := A.sort (· ≤ ·)
  have e : (l : Bag) = A := Multiset.sort_eq A (· ≤ ·)
  refine ⟨l.length,l.get,?_,?_⟩
  · intro i j ij
    rcases ij.eq_or_lt with eq|lt
    · subst j; exact le_rfl
    exact List.pairwise_iff_get.mp (Multiset.pairwise_sort A (· ≤ ·)) i j lt
  · have h := Multiset.sum_map_singleton (l : Bag)
    rw [Multiset.map_coe,Multiset.sum_coe,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn] at h
    simpa [listBag,List.ofFn_get,e,Function.comp_def] using h

lemma list_map {a : ℕ} (f : Fin a → ℕ) (g : ℕ → ℕ) :
    listBag (fun i => g (f i)) = (listBag f).map g := by
  change _ = (Multiset.mapAddMonoidHom g) (listBag f)
  unfold listBag
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (Multiset.map_singleton _ _).symm

def demands (D : ℕ) (d : Demands) : Bag :=
  listBag (fun i => 2*D+1+d.u i) + listBag (fun j => 2*D+1-d.v j)

theorem represent (D : ℕ) (A : Bag) : ∃ d : Demands, demands D d = A := by
  let hi := A.filter (fun v => 2*D+1 ≤ v)
  let lo := A.filter (fun v => ¬2*D+1 ≤ v)
  obtain ⟨a,u,hu,eu⟩ := list_sorted (hi.map (fun v => v-(2*D+1)))
  obtain ⟨b,v,hv,ev⟩ := list_sorted (lo.map (fun v => 2*D+1-v))
  have pos (i) : 1 ≤ v i := by
    have m : v i ∈ listBag v := list_mem.mpr ⟨i,rfl⟩
    rw [ev] at m
    obtain ⟨w,hw,e⟩ := Multiset.mem_map.mp m
    have := (Multiset.mem_filter.mp hw).2
    omega
  have le : listBag (fun i => 2*D+1+u i) = hi := by
    rw [list_map u (fun w => 2*D+1+w),eu,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id hi]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  have re : listBag (fun i => 2*D+1-v i) = lo := by
    rw [list_map v (fun w => 2*D+1-w),ev,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id lo]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  refine ⟨⟨a,b,u,v,hu,hv,pos⟩,?_⟩
  change listBag (fun i => 2*D+1+u i) + listBag (fun i => 2*D+1-v i) = A
  rw [le,re]
  exact Multiset.filter_add_not _ _

def ge (A : Bag) (k : ℕ) := (A.filter (fun v => k ≤ v)).card

lemma ge_add (A B : Bag) (k) : ge (A+B) k = ge A k + ge B k := by
  simp [ge,Multiset.filter_add]

lemma ge_list {a} (f : Fin a → ℕ) (k) : ge (listBag f) k = tailCount f k := by
  let F : Bag →+ ℕ := { toFun := fun A => ge A k, map_zero' := by simp [ge],
                         map_add' := fun A B => ge_add A B k }
  have one (v : ℕ) : F {v} = if k ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => k ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (listBag f) = _
  rw [listBag,map_sum,tailCount,card_filter]
  exact sum_congr rfl fun i _ => one (f i)

lemma demanded_count (D : ℕ) (d : Demands) : (demands D d).card = d.a+d.b := by
  rw [demands,Multiset.card_add,list_size,list_size]

lemma ge_up (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) :
    ge (demands D d) (2*D+1+k) = tailCount d.u k := by
  rw [demands,ge_add,ge_list,ge_list]
  have zero : (univ.filter fun i => 2*D+1+k ≤ 2*D+1-d.v i) = ∅ := by ext; simp; omega
  simp only [tailCount,zero,card_empty,add_zero,Nat.add_le_add_iff_left]

lemma ge_down (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 2*D+1) :
    ge (demands D d) (2*D+2-k) + tailCount d.v k = d.a+d.b := by
  rw [demands,ge_add,ge_list,ge_list]
  have all : (univ.filter fun i => 2*D+2-k ≤ 2*D+1+d.u i) = univ := by ext; simp; omega
  have low : (univ.filter fun i => 2*D+2-k ≤ 2*D+1-d.v i) =
      (univ.filter fun i => ¬k ≤ d.v i) := by ext; simp; omega
  unfold tailCount
  rw [all,card_univ,Fintype.card_fin,low,add_assoc,add_comm (filter _ _).card,
      card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

lemma lower {D k : ℕ} {d : Demands} (h : ∀ v ∈ demands D d, D+k < v) (j) :
    d.v j + k ≤ D := by
  have := h _ (Multiset.mem_add.mpr (Or.inr (list_mem.mpr ⟨j,rfl⟩)) :
    2*D+1-d.v j ∈ demands D d)
  omega

lemma compare_raw {D k : ℕ} {d e : Demands} (pos : ∀ v ∈ demands D e, D+k < v)
    (h : ∀ w, ge (demands D d) w ≤ ge (demands D e) w) : Dominates e d := by
  have size : d.a+d.b ≤ e.a+e.b := by
    rw [← demanded_count D d,← demanded_count D e]
    simpa [ge] using h 0
  refine ⟨size,?_,?_⟩
  · intro j hj
    rw [← ge_up D d hj,← ge_up D e hj]
    exact h _
  · intro j hj
    by_cases js : j ≤ 2*D+1
    · have := ge_down D d hj js
      have := ge_down D e hj js
      have := h (2*D+2-j)
      omega
    · have z : (univ.filter fun i => j ≤ e.v i) = ∅ := by
        ext i
        have := lower pos i
        simp; omega
      rw [tailCount,z,card_empty]
      omega
end PrescribedSums
end Mod_Demands

-- ==================== Virtual.lean ====================
section Mod_Virtual
/-!
Finite tail order and truncation of the set of virtual labels.
Liuning Peng with OpenAI Codex. See PrescribedSums.md for the argument
and the source in Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
abbrev Indices := Finset ℕ

def Beyond (X Y : Indices) : Prop := ∀ k, after X k ≤ after Y k

lemma Beyond.size {X Y : Indices} (h : Beyond X Y) : X.card ≤ Y.card := by
  simpa [after] using h 0

lemma Beyond.trans {X Y Z : Indices} (u : Beyond X Y) (v : Beyond Y Z) : Beyond X Z :=
  fun k => (u k).trans (v k)

def total (S : Indices) := ∑ i ∈ S, i

lemma above_sum {S : Indices} {M : ℕ} (h : ∀ i ∈ S, i < M) :
    (∑ k ∈ range M, after S k) = total S + S.card := by
  simp only [after,card_filter]
  rw [sum_comm]
  have e (i) (hi : i ∈ S) :
      (∑ k ∈ range M, if k ≤ i then 1 else 0) = i+1 := by
    rw [← card_filter,show (range M).filter (· ≤ i) = range (i+1) by
      ext x; have := h i hi; simp; omega,card_range]
  rw [sum_congr rfl e,sum_add_distrib]
  simp [total]

lemma strict_total {S T : Indices} (h : Beyond S T) (ne : S ≠ T) :
    total S + S.card < total T + T.card := by
  have ex : ∃ k, after S k < after T k := by
    by_contra! bad
    exact ne (ext_after (fun k => le_antisymm (h k) (bad k)))
  obtain ⟨k,hk⟩ := ex
  let M := total S + total T + k + 1
  have left (A : Indices) (i) (hi : i ∈ A) : i ≤ total A :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have u (i) (hi : i ∈ S) : i < M := by have := left _ _ hi; unfold M; omega
  have v (i) (hi : i ∈ T) : i < M := by have := left _ _ hi; unfold M; omega
  rw [← above_sum u, ← above_sum v]
  exact sum_lt_sum (fun k _ => h k) ⟨k,mem_range.mpr (by unfold M; omega),hk⟩

lemma truncate_dominating {X Y : Indices} {cap : ℕ}
    (h : Beyond X Y) (cx : X.card ≤ cap) (cy : cap ≤ Y.card) :
    ∃ Z : Indices, Z ⊆ Y ∧ Z.card = cap ∧ Beyond X Z := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases cy.eq_or_lt with e|lt
    · exact ⟨Y,Subset.refl _,e.symm,h⟩
    have pos := card_pos.mp (show 0 < Y.card by omega)
    let u := Y.min' pos
    have mem : u ∈ Y := min'_mem Y pos
    have size := card_erase_of_mem mem
    have dom : Beyond X (Y.erase u) := by
      intro k
      rcases le_or_gt k u with ku|uk
      · have e : (Y.erase u).filter (k ≤ ·) = Y.erase u := by
          apply filter_true_of_mem
          intro i hi
          exact ku.trans (min'_le Y i (mem_erase.mp hi).2)
        rw [after,after,e]
        have := card_filter_le X (k ≤ ·)
        omega
      · have e : (Y.erase u).filter (k ≤ ·) = Y.filter (k ≤ ·) := by
          ext i; simp; grind
        rw [after,after,e]; exact h k
    obtain ⟨Z,hz,sz,dz⟩ := ih _ (erase_ssubset mem) dom (by omega)
    exact ⟨Z,hz.trans (erase_subset _ _),sz,dz⟩

def labels (D : ℕ) (V : Indices) : Bag :=
  ∑ i ∈ V, ({D+1+i} : Bag)

lemma labels_card (D : ℕ) (V : Indices) : (labels D V).card = V.card := by
  simp [labels,Multiset.card_sum]
lemma labels_sum (D : ℕ) (V : Indices) : (labels D V).sum = (D+1)*V.card + total V := by
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
  rw [sum_add_distrib]; simp [total,mul_comm]
lemma labels_tail (D : ℕ) (V : Indices) (w : ℕ) :
    ge (labels D V) w = after V (w-(D+1)) := by
  let F : Bag →+ ℕ :=
    { toFun := fun A => ge A w
      map_zero' := by simp [ge]
      map_add' := fun A B => ge_add A B w }
  have one (v : ℕ) : F {v} = if w ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => w ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (labels D V) = _
  rw [labels,map_sum,after,card_filter]
  apply sum_congr rfl
  intro i _
  rw [one]
  split_ifs <;> omega

lemma weight_growth {V W : Indices} (D k : ℕ) (h : Beyond V W)
    (vl : ∀ i ∈ V, k ≤ i) (wl : ∀ i ∈ W, k ≤ i) :
    (labels D V).sum + (D+1+k)*W.card ≤ (labels D W).sum + (D+1+k)*V.card := by
  have layer (S : Indices) (hs : ∀ i ∈ S, k ≤ i) :
      ∑ i ∈ range k, after S i = k*S.card := by
    calc
      _ = ∑ _i ∈ range k, S.card := by
        apply sum_congr rfl
        intro i hi
        unfold after
        rw [filter_true_of_mem (fun j hj => (mem_range.mp hi).le.trans (hs j hj))]
      _ = _ := by simp
  let M := total V + total W + 1
  have bound (S : Indices) (i) (hi : i ∈ S) : i ≤ total S :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have va (i) (hi : i ∈ V) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have wa (i) (hi : i ∈ W) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have e := above_sum va
  have f := above_sum wa
  rw [sum_range_add,sum_range_succ,layer V vl] at e
  rw [sum_range_add,sum_range_succ,layer W wl] at f
  have vk : after V k = V.card := by unfold after; rw [filter_true_of_mem vl]
  have wk : after W k = W.card := by unfold after; rw [filter_true_of_mem wl]
  have le : (∑ i ∈ range M, after V (k+1+i)) ≤ ∑ i ∈ range M, after W (k+1+i) :=
    sum_le_sum fun _ _ => h _
  rw [labels_sum,labels_sum]
  nlinarith only [e,f,vk,wk,le]

end PrescribedSums
end Mod_Virtual

-- ==================== Closure.lean ====================
section Mod_Closure
/-!
Maximal postfixed sets of auxiliary labels. The output at the maximum
must be fixed, unless it exceeds a specific cardinality bound.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou (2005).
-/
open Finset
namespace PrescribedSums

structure Problem where
  D : ℕ
  k : ℕ
  A : Bag
  count : A.card = k
  large : ∀ v ∈ A, D+k < v
  space : k < D
  room : 2*A.sum < (D+k)*(D+k+1)

namespace Problem
variable (p : Problem) (V W : Indices)

noncomputable def data : Demands := (represent p.D (p.A + labels p.D V)).choose

lemma realize : demands p.D (p.data V) = p.A + labels p.D V :=
  (represent p.D _).choose_spec

lemma size : (p.data V).a + (p.data V).b = p.k + V.card := by
  rw [← demanded_count p.D (p.data V),p.realize,Multiset.card_add,labels_card,p.count]

def valid (V : Indices) (k : ℕ) := ∀ i ∈ V, k ≤ i

lemma lower_input (h : valid V p.k) :
    ∀ w ∈ demands p.D (p.data V), p.D+p.k < w := by
  rw [p.realize]
  intro w hw
  rcases Multiset.mem_add.mp hw with ha|hb
  · exact p.large w ha
  · obtain ⟨i,hi,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := h i hi
    omega

noncomputable def resp : Matching (p.data V) := solve _
noncomputable def output : Indices := (p.resp V).S.filter (p.k ≤ ·)

lemma valid_output : valid (p.output V) p.k := fun _ hi => (mem_filter.mp hi).2

lemma response_card : (p.output V).card = after (p.resp V).S p.k := rfl

lemma compare (vw : Beyond V W) (hw : valid W p.k) : Beyond (p.output V) (p.output W) := by
  have dom : Dominates (p.data W) (p.data V) := by
    apply compare_raw (p.lower_input W hw)
    intro x
    rw [p.realize,p.realize,ge_add,ge_add,labels_tail,labels_tail]
    exact Nat.add_le_add_left (vw _) _
  intro l
  have e (Z : Indices) : after (p.output Z) l = after (p.resp Z).S (max p.k l) := by
    simp only [after,output,filter_filter,max_le_iff]
  rw [e,e]
  exact (comparison (p.resp V) (p.resp W) dom _).1

lemma bounded (cap : p.k + V.card < p.D) (small : V ⊆ range (p.A.sum+1)) :
    p.output V ⊆ range (p.A.sum+1) := by
  intro i hi
  have m := (mem_filter.mp hi).1
  rw [(p.resp V).up] at m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have e := slot_le (p.resp V).T j.val
  rw [(p.resp V).tc] at e
  have sz := p.size V
  have high : 2*p.D+1+(p.data V).u j ∈ demands p.D (p.data V) :=
    Multiset.mem_add.mpr (Or.inl (list_mem.mpr ⟨j,rfl⟩))
  rw [p.realize] at high
  rw [mem_range]
  rcases Multiset.mem_add.mp high with ha|hb
  · obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem ha
    have f := congrArg Multiset.sum hR
    rw [Multiset.sum_cons] at f
    omega
  · obtain ⟨k,hk,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := mem_range.mp (small hk)
    omega

structure Good : Prop where
  high : valid V p.k
  bounded : V ⊆ range (p.A.sum+1)
  space : p.k + V.card < p.D
  grows : Beyond V (p.output V)

lemma maximal :
    ∃ V, p.Good V ∧ (p.output V = V ∨
      (p.k + V.card + 1 = p.D ∧ V.card < (p.output V).card)) := by
  classical
  let S := (range (p.A.sum+1)).powerset.filter fun Z => p.Good Z
  have empty : p.Good ∅ := by
    refine ⟨fun _ hi => by simp at hi,empty_subset _,by simpa using p.space,?_⟩
    intro k
    simp [after]
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr empty.bounded,empty⟩⟩
  obtain ⟨V,hv,best⟩ := exists_max_image S (fun Z => total Z + Z.card) ne
  have good := (mem_filter.mp hv).2
  have cap := good.space
  have grow := good.grows
  have bound := p.bounded V cap good.bounded
  have fixed (Z : Indices) (sub : Z ⊆ p.output V) (space : p.k + Z.card < p.D)
      (le : Beyond V Z) : Z = V := by
    have high : valid Z p.k := fun i hi => p.valid_output V i (sub hi)
    have post : Beyond Z (p.output Z) := by
      refine Beyond.trans ?_ (p.compare V Z le high)
      exact fun k => card_le_card (filter_subset_filter _ sub)
    have hZ : p.Good Z := ⟨high,sub.trans bound,space,post⟩
    have m := best Z (mem_filter.mpr ⟨mem_powerset.mpr hZ.bounded,hZ⟩)
    exact (by_contra fun neq => (not_lt_of_ge m) (strict_total le (Ne.symm neq)))
  refine ⟨V,good,?_⟩
  by_cases eq : p.k + (p.output V).card < p.D
  · exact .inl (fixed _ (Subset.refl _) eq grow)
  obtain ⟨Z,sz,card,dom⟩ := truncate_dominating (cap:=p.D-p.k-1) grow (by omega) (by omega)
  have := fixed Z sz (by omega) dom
  subst Z
  exact .inr ⟨by omega,by omega⟩
end Problem
end PrescribedSums
end Mod_Closure

-- ==================== Positions.lean ====================
section Mod_Positions
/-!
Actual coordinates of the simultaneous matching, after adjoining a
postfixed set of virtual labels. Liuning Peng with OpenAI Codex.
-/
namespace PrescribedSums.Problem
open Finset
variable (p : Problem) (V : Indices)

abbrev I := Fin (p.data V).a ⊕ Fin (p.data V).b

noncomputable def x (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val)
    (fun j => slot (p.resp V).S j.val + (p.data V).v j) i

noncomputable def y (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val + (p.data V).u j)
    (fun j => slot (p.resp V).S j.val) i

lemma incX (j : Fin (p.data V).b) : p.x V (.inr j) ∈ (p.resp V).T := by
  rw [(p.resp V).down]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma incY (j : Fin (p.data V).a) : p.y V (.inl j) ∈ (p.resp V).S := by
  rw [(p.resp V).up]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma injX : Function.Injective (p.x V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Fin.ext ((slot_strict _).injective e))
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incX V j)).elim
  · exact ((slot_spec _ _).2.1 (e ▸ p.incX V i)).elim
  · exact congrArg Sum.inr ((start_strict (p.data V).hv _).injective e)

lemma injY : Function.Injective (p.y V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((start_strict (p.data V).hu _).injective e)
  · exact ((slot_spec _ _).2.1 (e ▸ p.incY V i)).elim
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incY V j)).elim
  · exact congrArg Sum.inr (Fin.ext ((slot_strict _).injective e))

lemma reverse_bound (g : p.Good V) (i : Fin (p.data V).b) :
    p.y V (.inr i) + (p.output V).card < p.k + V.card := by
  have grow := g.grows.size
  have h := parts (p.resp V).S p.k
  rw [(p.resp V).sc,← p.response_card] at h
  have sz := p.size V
  have real : slot (p.resp V).S i.val < p.k :=
    (earlier _ _ _).mpr (by omega)
  have le : before (p.resp V).S (slot (p.resp V).S i.val) ≤ before (p.resp V).S p.k :=
    card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans real⟩)
  have eq := slots (p.resp V).S (slot (p.resp V).S i.val)
  rw [(slot_spec _ _).1] at eq
  change slot (p.resp V).S i.val + _ < _
  omega

lemma boundX (g : p.Good V) (i : p.I V) :
    p.x V i < p.D ∧ ((V.card < (p.output V).card) → p.x V i + 1 < p.D) := by
  have sp := g.space
  rcases i with i|i
  · change slot (p.resp V).T i.val < _ ∧ (_ → slot (p.resp V).T i.val + 1 < _)
    have h := slot_le (p.resp V).T i.val
    rw [(p.resp V).tc] at h
    have := p.size V
    omega
  · change p.y V (.inr i) + (p.data V).v i < p.D ∧
      (_ → p.y V (.inr i) + (p.data V).v i + 1 < p.D)
    have := p.reverse_bound V g i
    have := g.grows.size
    have := lower (p.lower_input V g.high) i
    omega

noncomputable def lowPos := univ.image (p.x V)
noncomputable def highPos := univ.image (p.y V)
noncomputable def real := (p.highPos V).filter (· < p.k)

lemma high_cut (g : p.Good V) :
    (p.highPos V).filter (p.k ≤ ·) = p.output V := by
  ext i
  simp only [highPos,mem_filter,mem_image,mem_univ,true_and,output]
  constructor
  · rintro ⟨⟨j,rfl⟩,hk⟩
    rcases j with j|j
    · exact ⟨p.incY V j,hk⟩
    · have := p.reverse_bound V g j
      have := g.grows.size
      omega
  · rintro ⟨hi,hk⟩
    rw [(p.resp V).up] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨⟨.inl j,rfl⟩,hk⟩

lemma low_size : (p.lowPos V).card = p.k + V.card := by
  simp only [lowPos,card_image_of_injective _ (p.injX V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]

lemma real_size (g : p.Good V) :
    (p.real V).card + (p.output V).card = p.k + V.card := by
  have e := parts (p.highPos V) p.k
  rw [after,p.high_cut V g] at e
  change _ = _ at e
  have edge : (p.highPos V).card = p.k+V.card := by
    simp only [highPos,card_image_of_injective _ (p.injY V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]
  exact e.trans edge

lemma real_sub : p.real V ⊆ range p.k :=
  fun _ h => mem_range.mpr (mem_filter.mp h).2

lemma cover_high (g : p.Good V) {M : Type} [AddCommMonoid M] (F : ℕ → M) :
    (∑ i, F (p.y V i)) =
      (∑ i ∈ p.real V, F i) + ∑ i ∈ p.output V, F i := by
  rw [← sum_image (f:=F) (g:=p.y V) (p.injY V).injOn]
  have eq := sum_filter_add_sum_filter_not (p.highPos V) (· < p.k) F
  simp only [not_lt,p.high_cut V g] at eq
  exact eq.symm

lemma wants (g : p.Good V) :
    (∑ i, ({p.D-p.x V i + (p.D+1+p.y V i)} : Bag)) = p.A + labels p.D V := by
  rw [← p.realize V,demands,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inl i)).1
    change ({p.D-slot (p.resp V).T i.val + (p.D+1+
      (slot (p.resp V).T i.val + (p.data V).u i))} : Bag) = _
    change slot (p.resp V).T i.val < p.D at this
    congr 1
    dsimp only
    omega
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inr i)).1
    change slot (p.resp V).S i.val + (p.data V).v i < p.D at this
    change ({p.D-(slot (p.resp V).S i.val + (p.data V).v i) +
      (p.D+1+slot (p.resp V).S i.val)} : Bag) = _
    congr 1
    dsimp only
    omega
end PrescribedSums.Problem
end Mod_Positions

-- ==================== Fixed.lean ====================
section Mod_Fixed
/-!
The virtual demands close. Liuning Peng with OpenAI Codex.
A maximal postfixed set cannot overflow the available low labels.
-/
open Finset
namespace PrescribedSums.Problem
variable (p : Problem) (V : Indices)

lemma totals (g : p.Good V) :
    (∑ i ∈ p.lowPos V, (p.D-i)) + (labels p.D (p.real V)).sum +
      (labels p.D (p.output V)).sum = p.A.sum + (labels p.D V).sum := by
  have h := congrArg Multiset.sum (p.wants V g)
  simp only [Multiset.sum_sum,Multiset.sum_singleton,Multiset.sum_add] at h
  rw [sum_add_distrib,p.cover_high V g (fun i => p.D+1+i)] at h
  unfold lowPos
  rw [sum_image (p.injX V).injOn,add_assoc]
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton] at h ⊢
  exact h

lemma full_left (D : ℕ) (pos : 0 < D) :
    2 * ((∑ i ∈ range (D-1), (D-i))+1) = D*(D+1) := by
  have e : (∑ i ∈ range D, (D-i)) + ∑ i ∈ range D, i = D*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range D, D := sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le
      _ = D*D := by simp
  have w : ∑ i ∈ range D, (D-i) = (∑ i ∈ range (D-1), (D-i))+1 := by
    conv_lhs => arg 1; rw [show D=D-1+1 by omega]
    rw [sum_range_succ,show D-(D-1)=1 by omega]
  have e' := sum_range_id_mul_two D
  have h : D*(D-1)+D = D*D := by rw [← Nat.mul_succ]; congr 1; omega
  nlinarith only [w,h,e,e']

lemma full_right (D k : ℕ) :
    2*(labels D (range k)).sum + D*(D+1) = (D+k)*(D+k+1) := by
  rw [labels_sum,card_range,total]
  have e := sum_range_id_mul_two k
  have h : k*(k-1)+k = k*k := by
    cases k with
    | zero => simp
    | succ k => rw [← Nat.mul_succ]; simp
  nlinarith only [e,h]

lemma missing (S : Indices) (h : S ⊆ range p.k) :
    (labels p.D (range p.k)).sum ≤
      (labels p.D S).sum + (p.D+p.k)*(p.k-S.card) := by
  have e : (labels p.D (range p.k)).sum =
      (labels p.D S).sum + ∑ i ∈ range p.k \ S, (p.D+1+i) := by
    simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
    symm; rw [add_comm,sum_sdiff h]
  rw [e]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range p.k \ S, (p.D+p.k) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp (mem_sdiff.mp hi).1
      omega
    _ = _ := by
      have z := card_sdiff_add_card_eq_card h
      rw [card_range] at z
      rw [sum_const,smul_eq_mul,mul_comm]
      congr 1; omega

lemma no_overflow (g : p.Good V) (full : p.k + V.card + 1 = p.D)
    (more : V.card < (p.output V).card) : False := by
  have low : p.lowPos V = range (p.D-1) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      have := (p.boundX V g j).2 more
      rw [mem_range]; omega
    · rw [card_range,p.low_size]; omega
  have sum := p.totals V g
  rw [low] at sum
  have grow := weight_growth p.D p.k g.grows g.high (p.valid_output V)
  have left := full_left p.D (by omega)
  have right := full_right p.D p.k
  have miss := p.missing _ (p.real_sub V)
  have eq := p.real_size V g
  have e : (p.D+p.k)*(p.k-(p.real V).card) + (p.D+p.k)*V.card =
      (p.D+p.k)*(p.output V).card := by
    rw [← Nat.mul_add]; congr 1; omega
  have room := p.room
  nlinarith only [sum,grow,left,right,miss,e,more,room]

theorem closed : ∃ V, p.Good V ∧ p.output V = V := by
  obtain ⟨V,g,f|⟨e,h⟩⟩ := p.maximal
  · exact ⟨V,g,f⟩
  · exact (p.no_overflow V g e h).elim

lemma complete_high (g : p.Good V) (fix : p.output V = V) : p.real V = range p.k := by
  have e := p.real_size V g
  rw [fix] at e
  exact eq_of_subset_of_card_le (p.real_sub V) (by rw [card_range]; omega)

end PrescribedSums.Problem
end Mod_Fixed

-- ==================== Splice.lean ====================
section Mod_Splice
/-!
Eliminating virtual labels from an exact partition.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset
abbrev Bins := Multiset Bag

def Proper (B : Bag) := 2 ≤ B.card ∧ ∀ i ∈ B, 1 ≤ i
def Realizes (A X : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum = X ∧ ∀ B ∈ P, Proper B

lemma whole_mem {v : ℕ} {P : Bins} (h : v ∈ P.sum) : ∃ B ∈ P, v ∈ B := by
  induction P using Multiset.induction_on with
  | empty => simp at h
  | cons B P ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨B,by simp,h⟩
    · obtain ⟨C,hc,e⟩ := ih h
      exact ⟨C,by simp [hc],e⟩

lemma Proper.avoid {B : Bag} (h : Proper B) : B.sum ∉ B := by
  have weight (T : Bag) (hp : ∀ i ∈ T, 1 ≤ i) : T.card ≤ T.sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih =>
      have := hp v (by simp)
      have := ih (fun i hi => hp i (by simp [hi]))
      rw [Multiset.sum_cons,Multiset.card_cons]
      omega
  intro bad
  obtain ⟨T,eq⟩ := Multiset.exists_cons_of_mem bad
  have e := congrArg Multiset.sum eq
  rw [Multiset.sum_cons] at e
  have size := h.1
  rw [eq,Multiset.card_cons] at size
  have := weight T (fun i hi => h.2 i (by rw [eq]; simp [hi]))
  omega

theorem cancel_one {v : ℕ} {A X : Bag}
    (sol : Realizes ({v}+A) ({v}+X)) : Realizes A X := by
  obtain ⟨P,assign,total,good⟩ := sol
  have m : v ∈ P.map Multiset.sum := by rw [assign]; simp
  obtain ⟨B,bm,w⟩ := Multiset.mem_map.mp m
  have pb := good B bm
  obtain ⟨Q,e⟩ := Multiset.exists_cons_of_mem bm
  have vq : v ∈ Q.sum := by
    have h : v ∈ P.sum := by rw [total]; simp
    rw [e,Multiset.sum_cons,Multiset.mem_add] at h
    exact h.resolve_left (fun bad => pb.avoid (by rwa [w]))
  obtain ⟨C,cm,vc⟩ := whole_mem vq
  have pc := good C (by rw [e]; simp [cm])
  obtain ⟨R,d⟩ := Multiset.exists_cons_of_mem cm
  obtain ⟨U,f⟩ := Multiset.exists_cons_of_mem vc
  refine ⟨(B+U) ::ₘ R,?_,?_,?_⟩
  · rw [e,d,Multiset.map_cons,Multiset.map_cons,w,Multiset.singleton_add] at assign
    have eq : C.sum ::ₘ (R.map Multiset.sum) = A := by
      apply add_left_cancel (a:=({v} : Bag))
      simpa only [Multiset.singleton_add] using assign
    rw [Multiset.map_cons,Multiset.sum_add,w]
    rw [f,Multiset.sum_cons] at eq
    exact eq
  · rw [e,d,Multiset.sum_cons,Multiset.sum_cons,f,← Multiset.singleton_add] at total
    rw [Multiset.sum_cons]
    apply add_left_cancel (a:=({v} : Bag))
    exact Eq.trans (by ac_rfl) total
  · intro W hw
    rcases Multiset.mem_cons.mp hw with rfl|wr
    · refine ⟨by rw [Multiset.card_add]; have := pb.1; omega,?_⟩
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact pb.2 i hi
      · exact pc.2 i (by rw [f]; simp [hi])
    · exact good W (by rw [e,d]; simp [wr])

theorem cancel_common {A X : Bag} (V : Bag)
    (sol : Realizes (A+V) (X+V)) : Realizes A X := by
  induction V using Multiset.induction_on with
  | empty => simpa using sol
  | cons v V ih =>
    rw [← Multiset.singleton_add,← add_assoc,← add_assoc,
        add_comm A ({v} : Bag),add_comm X ({v} : Bag),add_assoc,add_assoc] at sol
    exact ih (cancel_one sol)

lemma realize_pairs {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    Realizes (∑ i, ({a i + b i} : Bag)) ((∑ i, ({a i} : Bag)) + ∑ i, ({b i} : Bag)) := by
  let f (i : ι) : Bag := {a i}+{b i}
  refine ⟨∑ i, ({f i} : Bins),?_,?_,?_⟩
  · change Multiset.mapAddMonoidHom Multiset.sum (∑ i, ({f i} : Bins)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change (({f i} : Bins).map Multiset.sum) = _
    simp [f]
  · rw [Multiset.sum_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Multiset.sum_singleton _
  · intro B hb
    obtain ⟨i,_,he⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp he]
    simp [Proper,f]
    exact ⟨pa i,pb i⟩

end PrescribedSums
end Mod_Splice

-- ==================== Fit.lean ====================
section Mod_Fit
/-!
Disjoint realization of demands of size at least the largest label.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice tri_step)

def Fits (n : ℕ) (A : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum ≤ row n

lemma Problem.fit (p : Problem) : Fits (p.D+p.k) p.A := by
  obtain ⟨V,g,fix⟩ := p.closed
  let low := ∑ i, ({p.D - p.x V i} : Bag)
  let real := labels p.D (range p.k)
  have top : (∑ i, ({p.D+1+p.y V i} : Bag)) = real + labels p.D V := by
    rw [p.cover_high V g (fun i => ({p.D+1+i} : Bag)),p.complete_high V g fix,fix]
    rfl
  have sol := realize_pairs (fun i => p.D-p.x V i) (fun i => p.D+1+p.y V i)
    (fun i => Nat.sub_pos_of_lt (p.boundX V g i).1) (fun _ => by omega)
  rw [p.wants V g, top,← add_assoc] at sol
  obtain ⟨P,assigned,cov,_⟩ := cancel_common (labels p.D V) (X:=low+real) sol
  have le : low ≤ row p.D := by
    have sub : p.lowPos V ⊆ range p.D := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (p.boundX V g j).1
    change (∑ i, ({p.D-p.x V i} : Bag)) ≤ _
    rw [← sum_image (f:=fun i => ({p.D-i} : Bag)) (g:=p.x V) (p.injX V).injOn]
    calc
      _ ≤ ∑ i ∈ range p.D, ({p.D-i} : Bag) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Multiset.zero_le _)
      _ = row p.D := by
        rw [row,← sum_range_reflect (fun i => ({i+1} : Bag)) p.D]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show p.D-1-i+1=p.D-i by omega]
  have eq : row (p.D+p.k) = row p.D + real := by
    rw [row,sum_range_add]
    unfold real row labels
    congr 1
    exact sum_congr rfl fun i _ => by rw [show p.D+i+1=p.D+1+i by omega]
  exact ⟨P,assigned,by rw [cov,eq]; exact add_le_add le le_rfl⟩

theorem large_fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, n < v)
    (room : A.sum < tri n) : Fits n A := by
  have lower : A.card * (n+1) ≤ A.sum := by
    clear room
    induction A using Multiset.induction_on with
    | empty => simp
    | cons v A ih =>
      have h := ih (fun w hw => hi w (by simp [hw]))
      have := hi v (by simp)
      rw [Multiset.card_cons,Multiset.sum_cons,Nat.succ_mul]
      omega
  have e := tri_twice n
  have space : 2*A.card < n := by
    exact Nat.lt_of_mul_lt_mul_right (show (2*A.card)*(n+1) < n*(n+1) by nlinarith)
  let p : Problem := {
    D := n-A.card
    k := A.card
    A := A
    count := rfl
    large := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; exact hi
    space := by omega
    room := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; omega
  }
  have h := p.fit
  change Fits (n-A.card+A.card) A at h
  rwa [Nat.sub_add_cancel (by omega : A.card ≤ n)] at h

theorem Fits.insert {n : ℕ} {A : Bag} (fit : Fits n A) :
    Fits (n+1) ((n+1) ::ₘ A) := by
  obtain ⟨P,h,le⟩ := fit
  refine ⟨({n+1} : Bag) ::ₘ P,by simp [h],?_⟩
  rw [Multiset.sum_cons,row,sum_range_succ,add_comm]
  exact add_le_add le le_rfl

theorem fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, v = 0 ∨ n ≤ v)
    (room : A.sum < tri n) : Fits n A := by
  induction A using Multiset.strongInductionOn generalizing n with
  | _ A ih =>
    by_cases zero : 0 ∈ A
    · obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem zero
      have f := ih R (by rw [e]; exact Multiset.lt_cons_self _ _) n (fun v hv => hi v (by rw [e];simp [hv]))
        (by rw [e,Multiset.sum_cons] at room; omega)
      obtain ⟨P,h,le⟩ := f
      exact ⟨(0 : Bag) ::ₘ P,by simp [h,e],by simpa using le⟩
    by_cases used : n ∈ A
    · cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem used
        rw [e]
        apply Fits.insert
        apply ih R (by rw [e];exact Multiset.lt_cons_self _ _)
        · intro v hv
          have := hi v (by rw [e];simp [hv])
          omega
        · rw [e,Multiset.sum_cons,tri_step] at room
          omega
    apply large_fits n A _ room
    intro v hv
    have nz : v ≠ 0 := by rintro rfl; contradiction
    have ne : v ≠ n := by rintro rfl; contradiction
    have := hi v hv
    omega

end PrescribedSums
end Mod_Fit

-- ==================== ChenStep.lean ====================
section Mod_ChenStep
/-!
The sole prescribed-sums premise, identified with Chen, Fu, Wang and Zhou,
Theorem 1.1 (2005), in a version with empty bins allowed.
Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

def Prescribed : Prop :=
  ∀ l m : ℕ, 1 ≤ l → ∀ t : Fin m → ℕ,
    (∑ i, t i) = tri l → (∑ i, little l (t i)) ≤ 1 →
    ∃ f : Fin m → Bag, (∑ i, f i) = row l ∧ ∀ i, (f i).sum = t i

lemma prescribed_layer (h : Prescribed) : OneLayer := by
  intro l c a b d e q pl hc ht hi
  let t : Fin (q+4) → ℕ :=
    Fin.cons a (Fin.cons b (Fin.cons d (Fin.cons e (fun _ : Fin q => c))))
  have expand {M : Type} [AddCommMonoid M] (F : ℕ → M) :
      (∑ i, F (t i)) = F a + (F b + (F d + (F e + q • F c))) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [t,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,Fintype.card_fin]
  have mass : ∑ i, t i = tri l := by
    have s := expand id
    simp only [id_eq,smul_eq_mul,mul_comm q c] at s
    omega
  have lim : ∑ i, little l (t i) ≤ 1 := by
    rw [expand (little l), show little l c = 0 from if_neg (by omega),smul_eq_mul,mul_zero]
    omega
  obtain ⟨f,hf,weight⟩ := h l (q+4) pl t mass lim
  have zero (i) (hz : t i = 0) : f i = 0 := by
    have sm := weight i
    have le := (row_length (f i) (fun v hv => by
      have vv : v ∈ row l := by rw [← hf]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp vv
      have := Multiset.mem_singleton.mp hj
      omega)).1
    exact Multiset.card_eq_zero.mp (by omega)
  let u := fun i : Fin q => f i.succ.succ.succ.succ
  let ia := (0 : Fin (q+4))
  let ib := (0 : Fin (q+3)).succ
  let id' := (0 : Fin (q+2)).succ.succ
  let ie := (0 : Fin (q+1)).succ.succ.succ
  have ta : t ia = a := by simp only [Fin.cons_zero,t,ia]
  have tb : t ib = b := by simp only [Fin.cons_zero,Fin.cons_succ,t,ib]
  have td : t id' = d := by simp only [Fin.cons_zero,Fin.cons_succ,t,id']
  have te : t ie = e := by simp only [Fin.cons_zero,Fin.cons_succ,t,ie]
  refine ⟨f ia,f ib,f id',f ie,∑ i, u i,(weight ia).trans ta,(weight ib).trans tb,
    (weight id').trans td,(weight ie).trans te,fun z => zero _ (ta.trans z),
    fun z => zero _ (tb.trans z),fun z => zero _ (td.trans z),fun z => zero _ (te.trans z),?_,?_⟩
  · apply Pack.batch
    intro i _
    apply Pack.single
    unfold u
    rw [weight]; simp [t]
  · rw [← hf,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [ia,ib,id',ie,u,add_assoc]

theorem long_rows_of_prescribed (h : Prescribed) : LongRows :=
  long_rows_of_one_layer (prescribed_layer h)
end PositiveBlocks
end Mod_ChenStep

-- ==================== Length.lean ====================
section Mod_Length
/-!
A cardinality bound from the stock of small entries.
Liuning Peng with OpenAI Codex.
-/
namespace PositiveBlocks
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {c n K m : ℕ}

def shortage (h : ℕ) : Bag →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun v => h-v))

lemma shortage_formula (h K : ℕ) (y : ℕ → ℕ) :
    shortage h (band K y) = ∑ i ∈ range K, y (i+1) * (h-(i+1)) := by
  unfold band
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (i+1)) (i+1)).map (fun v => h-v)).sum = _
  simp [Multiset.sum_replicate,smul_eq_mul]

lemma row_bound (s : Bag) (h : ℕ) : s.card * h ≤ s.sum + shortage h s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v S ih =>
    have e : shortage h {v} = h-v := by
      change (({v} : Multiset ℕ).map (fun x => h-x)).sum = _
      simp
    rw [Multiset.card_cons,Nat.succ_mul,← Multiset.singleton_add,Multiset.sum_add,
      Multiset.sum_singleton,map_add,e]
    omega

lemma quadratic (h : ℕ) {y : ℕ → ℕ} (cap : ∀ i, 1 ≤ i → i ≤ K → y i ≤ 2) :
    shortage h (band K y) ≤ h*(h-1) := by
  rw [shortage_formula]
  let f := fun i => 2*(h-(i+1))
  have le : ∑ i ∈ range K, y (i+1) * (h-(i+1)) ≤ ∑ i ∈ range K, f i := by
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_right _ (cap _ (by omega) (mem_range.mp hi))
  have eq : (∑ i ∈ range h, f i) = h*(h-1) := by
    have e : ∑ i ∈ range h, (f i + f (h-1-i)) = ∑ _i ∈ range h, 2*(h-1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      dsimp [f]; omega
    rw [sum_add_distrib,sum_range_reflect, sum_const,card_range,smul_eq_mul] at e
    rw [show h*(2*(h-1)) = 2*(h*(h-1)) by ring] at e
    omega
  refine le.trans ?_
  rw [← eq]
  rcases le_total K h with kh|hk
  · exact sum_le_sum_of_subset_of_nonneg (range_mono kh) (fun _ _ _ => Nat.zero_le _)
  · refine le_of_eq (sum_subset (range_mono hk) ?_).symm
    intro i _ hi
    simp only [mem_range] at hi
    dsimp [f]; omega

theorem pad_by_stock {y : ℕ → ℕ} (pack : Pack c (band K y)) (pos : 0 < c)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (h : ℕ) (room : c + shortage h (band K y) < (n+1)*h) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  obtain ⟨f,hf,ef⟩ := pack.index pos ((weight_total K y).trans wt)
  have size (i) : (f i).card ≤ n := by
    have e := row_bound (f i) h
    have le : shortage h (f i) ≤ shortage h (band K y) := by
      rw [← ef,map_sum]
      exact single_le_sum (f:=fun j => shortage h (f j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hf] at e
    by_contra! bad
    have : (n+1)*h ≤ (f i).card*h := Nat.mul_le_mul_right h bad
    omega
  let z := fun i => n-(f i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← ef,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass
    omega
  refine ⟨fun i => f i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have he : v ∈ band K y := by rw [← ef]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem he).2
    · have := (Multiset.mem_replicate.mp hv).2
      omega
  · simp [Multiset.sum_replicate,hf]
  · rw [sum_add_distrib,ef,Fill.pool,total,split]

end PositiveBlocks
end Mod_Length

-- ==================== Prescribed.lean ====================
section Mod_Prescribed
/-!
A Lean proof of the prescribed-sums theorem and its consequence for Denewade 2.27.
Liuning Peng with OpenAI Codex. The single-set theorem is due to Chen,
Fu, Wang and Zhou, Taiwanese J. Math. (2005), Theorem 1.1. The scan
across layers follows @Alex-Bouchet, Left to Solve note 3261366.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice little Prescribed)

lemma sum_bins (P : Bins) : (P.map Multiset.sum).sum = P.sum.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons X P ih => simp [ih]

lemma sum_map_list {m : ℕ} (t : Fin m → ℕ) (F : ℕ → ℕ) :
    ((listBag t).map F).sum = ∑ i, F (t i) := by
  rw [← list_map,listBag,Multiset.sum_sum]
  simp

lemma enumerate {m : ℕ} (t : Fin m → ℕ) (P : Bins) (map : P.map Multiset.sum = listBag t) :
    ∃ f : Fin m → Bag, (∑ i, f i) = P.sum ∧ ∀ i, (f i).sum = t i := by
  induction m generalizing P with
  | zero =>
    have eq : P.card = 0 := by simpa [list_size] using congrArg Multiset.card map
    rw [Multiset.card_eq_zero.mp eq]
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have ex : t 0 ∈ P.map Multiset.sum := by rw [map]; exact list_mem.mpr ⟨0,rfl⟩
    obtain ⟨X,hx,e⟩ := Multiset.mem_map.mp ex
    obtain ⟨Q,eq⟩ := Multiset.exists_cons_of_mem hx
    rw [eq,Multiset.map_cons,e,← Multiset.singleton_add,listBag,Fin.sum_univ_succ] at map
    obtain ⟨f,hf,wf⟩ := ih (fun i => t i.succ) Q (add_left_cancel map)
    refine ⟨Fin.cons X f,?_,?_⟩
    · rw [eq,Multiset.sum_cons,Fin.sum_univ_succ]; simp [hf]
    · intro i
      exact Fin.cases (by simpa using e) (fun j => by simpa using wf j) i

lemma member_le {v : ℕ} {s : Bag} (h : v ∈ s) : v ≤ s.sum := by
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem h
  rw [e,Multiset.sum_cons]; omega

lemma reserve {l : ℕ} {A : Bag} (pos : 0 < A.sum)
    (lim : (A.map (little l)).sum ≤ 1) :
    ∃ w R, 0 < w ∧ A = w ::ₘ R ∧ ∀ i ∈ R, i=0 ∨ l ≤ i := by
  by_cases small : ∃ w ∈ A, 0 < w ∧ w < l
  · obtain ⟨w,hw,p,e⟩ := small
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    rw [eq,Multiset.map_cons,Multiset.sum_cons,show little l w = 1 from if_pos ⟨p,e⟩] at lim
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    have h := member_le (Multiset.mem_map.mpr ⟨v,hv,rfl⟩ :
        little l v ∈ R.map (little l))
    by_cases low : 0 < v ∧ v < l
    · rw [show little l v = 1 from if_pos low] at h
      omega
    · omega
  · have choose (s : Bag) (h : 0 < s.sum) : ∃ i ∈ s, 0 < i := by
      induction s using Multiset.induction_on with
      | empty => simp at h
      | cons i s ih =>
        by_cases z : i=0
        · rw [z,Multiset.sum_cons,zero_add] at h
          obtain ⟨v,hv,vp⟩ := ih h
          exact ⟨v,by simp [hv],vp⟩
        · exact ⟨i,by simp,by omega⟩
    obtain ⟨w,hw,p⟩ := choose A pos
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    by_contra! bad
    exact small ⟨v,by rw [eq];simp [hv],by omega,bad.2⟩

theorem chen_fu_wang_zhou : Prescribed := by
  intro l m pl t total lim
  have wt : (listBag t).sum = tri l := by
    simp only [listBag,Multiset.sum_sum,Multiset.sum_singleton,total]
  have pos : 0 < (listBag t).sum := by
    rw [wt]
    have := tri_twice l
    nlinarith
  obtain ⟨w,A,pw,e,large⟩ := reserve (l:=l) pos (by rw [sum_map_list]; exact lim)
  rw [e,Multiset.sum_cons] at wt
  obtain ⟨P,hp,le⟩ := fits l A large (by omega)
  obtain ⟨X,hx⟩ := exists_add_of_le le
  have wx : X.sum = w := by
    have eq : tri l = P.sum.sum + X.sum := by rw [tri,hx,Multiset.sum_add]
    rw [← sum_bins,hp] at eq
    omega
  obtain ⟨f,hf,ew⟩ := enumerate t (X ::ₘ P) (by rw [Multiset.map_cons,hp,wx,e])
  rw [Multiset.sum_cons,add_comm,hx.symm] at hf
  exact ⟨f,hf,ew⟩

end PrescribedSums

namespace PositiveBlocks
open OMA.S_finance_monotone_count_vector_blocks

theorem all_long_rows : LongRows :=
  long_rows_of_prescribed PrescribedSums.chen_fu_wang_zhou

theorem positive_all (c : ℕ) (hc : 0 < c) : All c :=
  (core_equiv.mp (long_iff_odd.mp all_long_rows)) c hc

theorem stock_solution {K c m n : ℕ} (hK : 1 ≤ K) (hk : K ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (h : ℕ) (room : c + (∑ i ∈ range K, y (i+1) * (h-(i+1))) < (n+1)*h) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have pack := (positive_all c (by omega)).small hk y down ⟨m,(weight_total K y).trans wt⟩
  exact pad_by_stock pack (by omega) mass wt h (by rwa [shortage_formula])
end PositiveBlocks
end Mod_Prescribed

-- ==================== Lift.lean ====================
section Mod_Lift
/-!
Realizing the original size and sum after length repair.
Liuning Peng with OpenAI Codex. Uses the price comparison and exchanges
following @Alex-Bouchet's notes 3261370 and 3262445.
-/
namespace Savings
open Finset
open PositiveBlocks (band Down)
open OMA.S_finance_monotone_count_vector_blocks

def encode : Bag →+ Bag :=
  { toFun := fun B => (B.filter (fun v => 2 ≤ v)).map (fun v => v-1)
    map_zero' := by simp
    map_add' := by intros; simp [Multiset.filter_add,Multiset.map_add] }

def decode : Bag →+ Bag := Multiset.mapAddMonoidHom (fun v => v+1)

lemma decode_size (B : Bag) : (decode B).card = B.card := Multiset.card_map _ _
lemma decode_weight (B : Bag) : (decode B).sum = weight B := by
  induction B using Multiset.induction_on with
  | empty => simp [weight]
  | cons i B ih =>
    have e : decode {i} = {i+1} := Multiset.map_singleton _ _
    rw [weight_cons,← Multiset.singleton_add,map_add,e,Multiset.sum_add,ih,Multiset.sum_singleton]
    omega

lemma encode_legal {B : Bag} {c : ℕ} (h : B.sum = c) : Legal c (encode B) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hv).2
    omega
  · rw [← decode_weight,← h]
    have e : decode (encode B) = B.filter (fun v => 2 ≤ v) := by
      change (((B.filter (fun v => 2 ≤ v)).map (fun v => v-1)).map (fun i => i+1)) = _
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (B.filter (fun v => 2 ≤ v))]
      exact Multiset.map_congr rfl fun v hv => Nat.sub_add_cancel (by
        have := (Multiset.mem_filter.mp hv).2; omega)
    rw [e]
    have eq := congrArg Multiset.sum (Multiset.filter_add_not (fun v => 2 ≤ v) B)
    rw [Multiset.sum_add] at eq
    omega

lemma encode_band (k : ℕ) (y : ℕ → ℕ) :
    encode (band (k+1) y) = band k (fun i => y (i+1)) := by
  unfold band
  rw [sum_range_succ',map_add,map_sum]
  have zero : encode (Multiset.replicate (y (0+1)) (0+1)) = 0 := by
    change ((Multiset.replicate _ _).filter (fun v : ℕ => 2 ≤ v)).map (fun v => v-1) = _
    simp [Multiset.mem_replicate]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (i+1+1)) (i+1+1)).filter (fun v => 2 ≤ v)).map (fun v => v-1) = _
  rw [Multiset.filter_eq_self.mpr (by
    intro x hx; have := (Multiset.mem_replicate.mp hx).2; omega)]
  simp

lemma stock (k : ℕ) (y : ℕ → ℕ) :
    decode (band k (fun i => y (i+1))) + Multiset.replicate (y 1) 1 = band (k+1) y := by
  unfold band
  rw [map_sum,sum_range_succ']
  congr 1
  apply sum_congr rfl
  intro i _
  change (Multiset.replicate _ _).map (fun i : ℕ => i+1) = _
  simp

lemma enumerate {P : Pool} {m : ℕ} (h : P.card=m) :
    ∃ B : Fin m → Bag, ∑ i, B i = P.sum ∧ ∀ i, B i ∈ P := by
  induction P using Multiset.induction_on generalizing m with
  | empty =>
    simp at h
    subst m
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | cons A P ih =>
    rw [Multiset.card_cons] at h
    subst m
    obtain ⟨B,e,ok⟩ := ih rfl
    refine ⟨Fin.cons A B,?_,?_⟩
    · rw [Fin.sum_univ_succ];simp [e]
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simp [ok]

lemma initial {k m c : ℕ} (y : ℕ → ℕ) (hc : k+1 ≤ c)
    (hy : ∀ v, 1 ≤ v → v < k+1 → y (v+1) ≤ y v)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ P : Pool, P.card = m ∧ P.sum = band k (fun i => y (i+1)) ∧ ∀ B ∈ P, Legal c B := by
  have down : Down (k+1) y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (PositiveBlocks.weight_total (k+1) y).trans wt
  have pack := (PositiveBlocks.positive_all c (by omega)).small hc y down ⟨m,w⟩
  obtain ⟨f,hf,e⟩ := pack.index (by omega) w
  refine ⟨∑ i, ({encode (f i)} : Pool),by simp [Multiset.card_sum],?_,?_⟩
  · simp only [Multiset.sum_sum,Multiset.sum_singleton,← map_sum,e,encode_band]
  · intro B hb
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp hi]
    exact encode_legal (hf i)

end Savings
end Mod_Lift

-- ==================== Twice.lean ====================
section Mod_Twice
/-!
Denewade 2.27 throughout c ≤ 2n.
Liuning Peng with OpenAI Codex. The positive grouping and length
repair follow the board arguments of @Alex-Bouchet, especially
#3261366, #3261370 and #3262445. See the accompanying note.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace Savings
open PositiveBlocks (band Down)
variable {n k m c : ℕ}

lemma moments (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    let H := band k (fun i => y (i+1))
    H.card + y 1 + y 0 = n*m ∧ weight H + y 1 = c*m := by
  intro H
  have first := (PositiveBlocks.mass_total (k+1) y).trans mass
  have second := (PositiveBlocks.weight_total (k+1) y).trans wt
  rw [← stock,Multiset.card_add,decode_size,Multiset.card_replicate] at first
  rw [← stock,Multiset.sum_add,decode_weight,Multiset.sum_replicate,smul_eq_mul,mul_one] at second
  exact ⟨first,second⟩

lemma reassemble (y : ℕ → ℕ) (P : Pool)
    (hp : P.card=m) (eq : P.sum=band k (fun i => y (i+1)))
    (ok : ∀ A ∈ P, Legal c A) (saves : ∀ A ∈ P, c-n ≤ A.sum)
    (mass : P.sum.card + y 1 + y 0 = n*m) (wt : weight P.sum + y 1 = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  obtain ⟨f,e,hf⟩ := enumerate hp
  let a := fun i => c-weight (f i)
  let b := fun i => n-((f i).card + a i)
  have sumA : (∑ i, a i) = y 1 := by
    have h : weight P.sum + ∑ i, a i = c*m := by
      rw [← e,weight,Multiset.sum_sum,Multiset.card_sum,← sum_add_distrib,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, c := by
          exact sum_congr rfl fun i _ => Nat.add_sub_of_le (ok _ (hf i)).cap
        _ = _ := by simp [mul_comm]
    exact Nat.add_left_cancel (h.trans wt.symm)
  have le (i) : (f i).card + a i ≤ n := by
    have h := saves _ (hf i)
    have w := (ok _ (hf i)).cap
    dsimp [a,weight] at *
    omega
  have sumB : ∑ i, b i = y 0 := by
    have h : P.sum.card + (∑ i, a i) + (∑ i, b i) = n*m := by
      rw [← e,Multiset.card_sum,← sum_add_distrib,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.add_sub_of_le (le i)
        _ = _ := by simp [mul_comm]
    rw [sumA] at h
    exact Nat.add_left_cancel (h.trans mass.symm)
  let B := fun i => decode (f i) + Multiset.replicate (a i) 1 + Multiset.replicate (b i) 0
  have pool : ∑ i, B i = countMultiset (k+1) y := by
    simp only [B,sum_add_distrib,← map_sum,Fill.pool,e,eq,sumA,sumB,stock]
    exact (PositiveBlocks.split _ _).symm
  refine ⟨B,fun i => ⟨?_,?_,?_⟩,pool⟩
  · simp only [B,Multiset.card_add,Multiset.card_replicate,decode_size]
    exact Nat.add_sub_of_le (le i)
  · intro v hv
    have mem : v ∈ countMultiset (k+1) y := by
      rw [← pool]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨j,hj,he⟩ := Multiset.mem_sum.mp mem
    rw [(Multiset.mem_replicate.mp he).2]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  · simp only [B,Multiset.sum_add,decode_weight,Multiset.sum_replicate,smul_eq_mul,
      mul_one,mul_zero,add_zero]
    exact Nat.add_sub_of_le (ok _ (hf i)).cap

lemma intermediate {n k m c : ℕ} (hk : k+1 ≤ c) (nc : n < c) (cn : c ≤ 2*n)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+1 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize (c-n) R ok
  have card := hp.trans hR
  have cover := e.trans r
  have H := moments y mass wt
  rw [← cover] at H
  have down : Down k (fun i => y (i+1)) := by
    intro i j _ ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy (j+1) (by omega)).trans (ih (by omega))
  have avg : 2*(c+(c-n))*P.card ≤ charge raw P.sum := by
    have h1 := hy 0 (by omega)
    rw [raw_total,card]
    have h := H.2
    unfold weight at h
    have a := H.1
    have w : (c-n)*m+n*m = c*m := by rw [← Nat.add_mul,Nat.sub_add_cancel nc.le]
    nlinarith only [h1,h,a,w]
  refine reassemble y P card cover best.ok (no_loss (by omega) best ?_) H.1 H.2
  intro u
  apply le_trans avg
  rw [cover]
  exact price_all (by omega) (by omega) down u

theorem twice :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ 2*n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk cn y hy mass wt
  rcases le_or_gt c n with h|h
  · exact PositiveBlocks.all_long_rows n K m c hn hK hm hk h y hy mass wt
  · cases K with
    | zero => omega
    | succ k => exact intermediate hk h cn y hy mass wt
end Savings
end Mod_Twice

end OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1.H1 := by
  intro n K m c hn _ hK hm _ hKc hc2n y _ _ hy mass wt _ _ _
  exact OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1_H1.Savings.twice
    n K m c (by omega) hK (by omega) (by omega) hc2n y hy mass wt

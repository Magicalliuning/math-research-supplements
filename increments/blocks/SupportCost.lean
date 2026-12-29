import ShiftRange

/-!
Length repair for bounded support using raw charges.
Liuning Peng with OpenAI Codex, using the length repair of @Alex-Bouchet
on the Denewade 2.27 board. No prefix comparison is needed here.
-/
namespace Savings.Support
open Savings.Shift
variable {s b c k p : ℕ} {P : Pool} {A B R : Bag}

def Fits (k : ℕ) (P : Pool) := ∀ i ∈ P.sum, i ≤ k

lemma inside (w : Fits k P) (ha : A ∈ P) (i) (hi : i ∈ A) : i ≤ k := by
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem ha
  exact w i (by rw [e,Multiset.sum_cons];simp [hi])

lemma average {f : ℕ → ℕ} {r : ℕ} (avg : r*P.card ≤ charge f P.sum)
    (hb : B ∈ P) (cheap : charge f B < r) : ∃ D ∈ P, r < charge f D := by
  by_contra! no
  have all (X : Pool) (inc : ∀ D ∈ X, D ∈ P) : charge f X.sum ≤ r*X.card := by
    induction X using Multiset.induction_on with
    | empty => simp
    | cons A X ih =>
      have := no A (inc _ (by simp))
      have := ih (fun Y hy => inc Y (by simp [hy]))
      rw [Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ]
      omega
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem hb
  have := all X (fun Y hy => by rw [e];simp [hy])
  rw [e,Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ] at avg
  omega

/-- For a tight row with minimum a and r other indices, a*r ≤ s-1.
If r ≥ 4 use (a-2)(r-4) ≥ 0. For smaller r use the support bound. -/
lemma raw_cap (pos : Pos A) (cap : weight A+b ≤ 2*s) (tight : Tight s A)
    (kn : 2*k+2+b ≤ s) (margin : 2*b+5 ≤ s) (width : ∀ i ∈ A, i≤k) :
    charge raw A ≤ 6*s-2*b := by
  rw [raw_total]
  by_cases zero : A.card = 0
  · rw [Multiset.card_eq_zero.mp zero];simp
  obtain ⟨a,R,e,lo⟩ := min_item (B:=A) (by omega)
  have aa : a ∈ A := by rw [e];simp
  have pa := pos a aa
  have ak := width _ aa
  have t := tight a R e
  have l := card_cost (B:=R) (a:=a) (fun i hi => lo i (by rw [e];simp [hi]))
  have rel : A.sum=a+R.sum ∧ A.card=R.card+1 := by simp [e]
  unfold weight at cap
  by_cases one : a=1
  · omega
  by_cases few : R.card ≤ 3
  · omega
  have off := Nat.mul_le_mul_left (a-2) (show 4 ≤ R.card by omega)
  have ee := congrArg (fun z => z*R.card) (show a-2+2=a by omega)
  change (a-2+2)*R.card = a*R.card at ee
  rw [Nat.add_mul] at ee
  omega

lemma no_regular (pc : 1 ≤ b) (cs : c+b=2*s) (margin : 2*b+5 ≤ s)
    (kn : 2*k+2+b ≤ s) (width : Fits k P) (h : Best c s P)
    (avg : (6*s-2*b)*P.card ≤ charge raw P.sum) (v : B ∈ P) (bad : B.sum<s)
    (many : 2 ≤ units c B) : False := by
  have cheap : charge raw B < 6*s-2*b := by
    have := (h.ok _ v).cap
    rw [raw_total];unfold weight at *;omega
  obtain ⟨A,ha,over⟩ := average avg v cheap
  have tight : Tight s A := by
    have n : c-(c-s)=s := by omega
    have step := tight_of_ready (c:=c) (n:=c-s) (B:=B) (P:=P)
      (by rwa [n]) v (by rwa [n]) (by omega) (.inl ⟨by omega,many⟩) A ha
    rwa [n] at step
  exact (not_le_of_gt over) (raw_cap (h.ok _ ha).pos (by have := (h.ok _ ha).cap; omega)
    tight kn margin (inside width ha))

/-- A partner q pays for the minimum p by saving q−2 compared with
the estimate twice the surplus. -/
lemma poor (pb : 1 ≤ b) (margin : 2*b ≤ s) (pos : Pos A)
    (width : ∀ i ∈ A, i≤s) (no : ¬ Rich b A) : charge index A ≤ s := by
  by_cases high : ∃ v ∈ A, 2 ≤ v
  · obtain ⟨p,R,e,pp,lo⟩ := minim high
    have pr := (pos_cons.mp (e ▸ pos : Pos (p ::ₘ R))).2
    have low : surplus R < b := by
      by_contra! large
      obtain ⟨q,hq,h2⟩ := exists_high pr (by omega)
      exact no ⟨p,R,e,pp,large,q,hq,lo q hq h2⟩
    rw [e,charge_cons,index,if_neg (by omega)]
    by_cases zero : surplus R=0
    · have := index_bound pr
      have := width p (by rw [e];simp)
      omega
    obtain ⟨q,hq,h2⟩ := exists_high pr (by omega)
    have pq := lo q hq h2
    obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hq
    rw [eu,pos_cons] at pr
    rw [eu] at low
    have := surplus_cons pr.2 pr.1
    have := index_bound pr.2
    rw [eu,charge_cons]
    have eq : index q=q := by unfold index;split <;> omega
    omega
  · have z : surplus A=0 := by
      by_contra! ne; exact high (exists_high pos (by omega))
    have := index_bound pos;omega

lemma rich (pb : 1 ≤ b) (margin : 2*b ≤ s) (kn : k≤s)
    (width : Fits k P) (h : Best c s P)
    (v : B ∈ P) (low : surplus B < b) (avg : s*P.card ≤ charge index P.sum) :
    ∃ D ∈ P, Rich b D := by
  have cheap := index_bound (h.ok _ v).pos
  obtain ⟨D,hd,price⟩ := average avg v (by omega)
  refine ⟨D,hd,?_⟩
  by_contra no
  exact (not_le_of_gt price) (poor pb margin (h.ok _ hd).pos
    (fun i hi => (inside width hd i hi).trans kn) no)
end Savings.Support

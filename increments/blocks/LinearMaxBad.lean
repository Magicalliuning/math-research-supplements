import LinearRich
import OneUnit

/-!
Maximal number of ones in a long row of a minimum-loss solution.
Liuning Peng with OpenAI Codex after @Alex-Bouchet #3265117.
-/
namespace Savings.Linear
open Savings.Odd (twos twos_weight twos_sum twos_pos substitute)
variable {b s c p j : ℕ} {A B D R : Bag} {P : Pool}

def units (c : ℕ) (B : Bag) := c-weight B

structure Worst (c s : ℕ) (P : Pool) (B : Bag) : Prop where
  best : Best c s P
  mem : B ∈ P
  bad : B.sum < s
  max : ∀ Q : Pool, Best c s Q → Q.card = P.card → Q.sum = P.sum →
    ∀ C ∈ Q, C.sum < s → units c C ≤ units c B

lemma worst_exists (best : Best c s P) (hb : B ∈ P) (bad : B.sum < s) :
    ∃ Q C, Q.card=P.card ∧ Q.sum=P.sum ∧ Worst c s Q C := by
  classical
  let H := fun i => ∃ Q : Pool, ∃ C ∈ Q, Best c s Q ∧ Q.card=P.card ∧
    Q.sum=P.sum ∧ C.sum<s ∧ weight C=i
  have ex : ∃ i, H i := ⟨_,P,B,hb,best,rfl,rfl,bad,rfl⟩
  obtain ⟨Q,C,hc,hq,card,tot,bc,wt⟩ := Nat.find_spec ex
  refine ⟨Q,C,card,tot,hq,hc,bc,?_⟩
  intro Z hz cn ze X hx bx
  have le := Nat.find_min' ex ⟨Z,X,hx,hz,cn.trans card,ze.trans tot,bx,rfl⟩
  unfold units; omega

lemma enough_twos (pos : Pos B) (bound : j+B.sum ≤ 2*B.card) :
    ∃ T, B=twos j + T := by
  induction j generalizing B with
  | zero => exact ⟨B,by simp [twos]⟩
  | succ j ih =>
    have e : 1 ∈ B := by
      by_contra miss
      have q := card_cost (B:=B) (a:=2) (fun v hv => by
        have := pos v hv
        have : v ≠ 1 := by rintro rfl;contradiction
        omega)
      omega
    obtain ⟨T,eq⟩ := Multiset.exists_cons_of_mem e
    rw [eq,Multiset.card_cons,Multiset.sum_cons] at bound
    obtain ⟨U,hU⟩ := ih (B:=T) (fun v hv => pos v (by rw [eq];simp [hv])) (by omega)
    exact ⟨U,by rw [eq,hU,twos,twos,Multiset.replicate_succ,Multiset.cons_add]⟩

lemma spare_twos (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1)
    (js : j+2*b ≤ s) : ∃ T, B = twos j + T := by
  have bad := h.bad
  unfold units weight at few
  exact enough_twos (h.best.ok B h.mem).pos (by omega)

lemma poor_bad (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1) :
    surplus B < b := by
  have bad := h.bad
  have le := (h.best.ok B h.mem).pos.le
  unfold units weight at few
  unfold surplus; omega

lemma not_same (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1)
    (don : p ::ₘ R ∈ P) (pp : 2 ≤ p) (budget : b ≤ surplus R) :
    B ≠ p ::ₘ R := by
  intro e
  have pb := poor_bad h cs few
  have pr := (pos_cons.mp (h.best.ok _ don).pos).2
  rw [e] at pb
  have := surplus_cons pr (p:=p) (by omega)
  omega

lemma impossible_exchange (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1)
    (don : p ::ₘ R ∈ P) (pp : 2 ≤ p) (budget : b ≤ surplus R)
    (j : ℕ) (js : j+2*b ≤ s) (jp : j ≤ p)
    (bc : p+1 ≤ 2*j+units c B) (dc : 2*j ≤ p+1+units c (p ::ₘ R))
    (save : s ≤ R.sum+j ∨ j=p) : False := by
  obtain ⟨T,e⟩ := spare_twos h cs few js
  have pb := h.best.ok _ h.mem
  have pd := h.best.ok _ don
  have cap := pb.cap
  have lim := pd.cap
  have po := pb.pos
  rw [e,pos_add] at po
  let B' := p ::ₘ T
  let D' := twos j+R
  have w : weight B = 2*j+weight T := by rw [e,weight_add,twos_weight]
  have d : weight D' = 2*j+weight R := by unfold D'; rw [weight_add,twos_weight]
  have w' : weight B' = weight T+p+1 := weight_cons _ _
  have dc' := dc
  unfold units at bc dc'
  rw [weight_cons] at lim dc'
  have lp : Legal c B' := ⟨pos_cons.mpr ⟨by omega,po.2⟩,by omega⟩
  have ld : Legal c D' := ⟨pos_add.mpr ⟨twos_pos _,(pos_cons.mp pd.pos).2⟩,by omega⟩
  have same : B'+D' = B+(p ::ₘ R) := by
    unfold B' D'
    rw [e,Multiset.cons_add,Multiset.add_cons]
    congr 1; ac_rfl
  have smB : B.sum=j+T.sum := by rw [e,Multiset.sum_add,twos_sum]
  have smD : D'.sum=j+R.sum := by unfold D';rw [Multiset.sum_add,twos_sum]
  have smB' : B'.sum=p+T.sum := Multiset.sum_cons _ _
  have bad := h.bad
  obtain ⟨Q,bq,mem,card,tot,eq⟩ :=
    substitute h.best h.mem don (not_same h cs few don pp budget) lp ld same (by
      unfold loss;rw [Multiset.sum_cons (a:=p) (s:=R)];omega)
  unfold loss at eq
  rw [Multiset.sum_cons (a:=p) (s:=R)] at eq
  have max := h.max Q bq card tot B' mem (by omega)
  unfold units at max
  omega

lemma rigid (h : Worst c s P B) (pb : 1 ≤ b) (hs : 64*b ≤ s)
    (cs : c+b=2*s) (few : units c B ≤ 1) (don : p ::ₘ R ∈ P)
    (pp : 2 ≤ p) (budget : b ≤ surplus R) (partner : ∃ q ∈ R, p ≤ q) :
    units c B=0 ∧ units c (p ::ₘ R)=0 ∧ p%2=0 ∧ s ≤ R.sum+p/2 := by
  let t := units c (p ::ₘ R)
  have dc : weight R + p + 1 + t = c := by
    have := (h.best.ok _ don).cap
    rw [← weight_cons]
    exact Nat.add_sub_of_le this
  obtain ⟨q,hq,pq⟩ := partner
  obtain ⟨U,e⟩ := Multiset.exists_cons_of_mem hq
  have eq : weight R = weight U + q + 1 := by rw [e,weight_cons]
  have small : t+1 < p := by
    by_contra! le
    exact impossible_exchange h cs few don pp budget p (by omega) le_rfl (by omega)
      (by change _ ≤ p+1+t;omega) (.inr rfl)
  let j := (p+1+t)/2
  have ej : 2*j ≤ p+1+t ∧ p+1+t ≤ 2*j+1 := by unfold j;omega
  have js : j+2*b ≤ s := by omega
  have sav : s ≤ R.sum+j := by
    have := (pos_cons.mp (h.best.ok _ don).pos).2.le
    unfold surplus at budget
    unfold weight at dc
    omega
  have stop : 2*j+units c B < p+1 := by
    by_contra! bc
    exact impossible_exchange h cs few don pp budget j js (by omega) bc ej.1 (.inl sav)
  change units c B=0 ∧ t=0 ∧ _
  omega

end Savings.Linear

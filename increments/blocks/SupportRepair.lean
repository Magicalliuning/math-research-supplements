import SupportCost

/-!
A local supply of twos suffices for a bounded donor.
Liuning Peng with OpenAI Codex. The three-row substitution and choice of
extremum build on the previous range and @Alex-Bouchet's length repair.
-/
namespace Savings.Support
open Savings.Shift
open Savings.Odd (twos twos_weight twos_sum twos_pos)
variable {s b c k p : ℕ} {P : Pool} {A B R : Bag}

lemma rigid_small (h : Worst c s P B) (hs : p+2*b ≤ s)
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

lemma three_small (h : Worst c s P B) (hs : p+2*b ≤ s) (cs : c+b=2*s)
    (z : units c B = 0) (don : p ::ₘ R ∈ P) (pp : 2 ≤ p)
    (budget : b ≤ surplus R) (partner : ∃ q ∈ R, p ≤ q)
    (ha : A ∈ P) (aa : 2 ≤ units c A) : False := by
  obtain ⟨_,tz,even,save⟩ := rigid_small h hs cs (by omega) don pp budget partner
  have bd := not_same h cs (by omega) don pp budget
  have ab : A ≠ B := by intro e;rw [e] at aa; omega
  have ad : A ≠ p ::ₘ R := by intro e;rw [e] at aa; omega
  have ld := h.best.ok _ don
  have la := h.best.ok _ ha
  have lb := h.best.ok _ h.mem
  have limit := ld.cap
  rw [weight_cons] at limit
  obtain ⟨q,hq,pq⟩ := partner
  obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hq
  have rwgt : weight R = weight U + q + 1 := by rw [eu,weight_cons]
  let j := p/2
  have ej : p = 2*j := by unfold j;omega
  have lj : j+1+2*b ≤ s := by omega
  obtain ⟨T,et⟩ := spare_twos h cs (by omega) lj
  let B' := p ::ₘ T
  let D' := twos j + R
  let A' := 1 ::ₘ A
  have wb : weight B = 2*(j+1)+weight T := by rw [et,weight_add,twos_weight]
  have wB : weight B' = weight T+p+1 := weight_cons _ _
  have wD : weight D' = 2*j + weight R := by unfold D';rw [weight_add,twos_weight]
  have wA : weight A' = weight A+1+1 := weight_cons _ _
  have sb : B.sum = j+1+T.sum := by rw [et,Multiset.sum_add,twos_sum]
  have sB : B'.sum = p+T.sum := Multiset.sum_cons _ _
  have sD : D'.sum = j+R.sum := by unfold D';rw [Multiset.sum_add,twos_sum]
  have sA : A'.sum = 1+A.sum := Multiset.sum_cons _ _
  have posT : Pos T := (pos_add.mp (et ▸ lb.pos : Pos (twos (j+1)+T))).2
  have posR := (pos_cons.mp ld.pos).2
  have cb := lb.cap
  unfold units at z aa
  have lB : Legal c B' := ⟨pos_cons.mpr ⟨by omega,posT⟩,by omega⟩
  have lD : Legal c D' := ⟨pos_add.mpr ⟨twos_pos _,posR⟩,by omega⟩
  have lA : Legal c A' := ⟨pos_cons.mpr ⟨le_rfl,la.pos⟩,by omega⟩
  obtain ⟨F,ef⟩ := Multiset.exists_cons_of_mem h.mem
  obtain ⟨G,eg⟩ := Multiset.exists_cons_of_mem (show p ::ₘ R ∈ F by
    rw [ef,Multiset.mem_cons] at don;exact don.resolve_left bd.symm)
  obtain ⟨W,ew⟩ := Multiset.exists_cons_of_mem (show A ∈ G by
    rw [ef,eg,Multiset.mem_cons,Multiset.mem_cons] at ha
    exact (ha.resolve_left ab).resolve_left ad)
  have pool : P=B ::ₘ (p ::ₘ R) ::ₘ A ::ₘ W := by rw [ef,eg,ew]
  let Q := B' ::ₘ D' ::ₘ A' ::ₘ W
  have card : Q.card=P.card := by simp [Q,pool]
  have same : Q.sum=P.sum := by
    have e : twos (j+1)=1 ::ₘ twos j := Multiset.replicate_succ _ _
    simp only [Q,pool,Multiset.sum_cons,B',D',A',et,e]
    simp only [← Multiset.singleton_add]
    ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q,Multiset.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|hx
    · exact lB
    · exact lD
    · exact lA
    · exact h.best.ok X (by rw [pool];simp [hx])
  have best := h.best.best Q card same valid
  have left : cost s P = loss s B + loss s (p ::ₘ R) + loss s A + cost s W := by
    simp [cost,pool,add_assoc]
  have right : cost s Q = loss s B' + loss s D' + loss s A' + cost s W := by
    simp [cost,Q,add_assoc]
  change s ≤ R.sum+j at save
  have bad := h.bad
  have eq : cost s Q = cost s P ∧ B'.sum < s := by
    unfold loss at left right
    have e : (p ::ₘ R).sum = p+R.sum := Multiset.sum_cons _ _
    omega
  have bq : Best c s Q := by
    refine ⟨valid,fun X cx sx good => ?_⟩
    rw [eq.1]
    exact h.best.best X (cx.trans card) (sx.trans same) good
  have high := h.max Q bq card same B' (by simp [Q]) eq.2
  unfold units at high
  omega

lemma unit_needs_two (pb : 1 ≤ b) (hs : k+2*b ≤ s) (margin : 2*b+5 ≤ s)
    (cs : c+b=2*s) (leg : Legal c A) (one : units c A=1)
    (poorA : ¬ Rich b A) (width : ∀ i ∈ A, i≤k) : 1 ≤ A.count 1 := by
  by_contra! few
  have po := leg.pos
  have all (i) (hi : i ∈ A) : 2 ≤ i := by
    have := po i hi
    have bad : i ≠ 1 := by
      intro e
      subst i
      have := Multiset.count_pos.mpr hi
      omega
    omega
  unfold units at one
  have nz : 1 ≤ A.card := by
    by_contra! bad
    rw [Multiset.card_eq_zero.mp (show A.card=0 by omega)] at one
    simp [weight] at one; omega
  obtain ⟨p,R,e,lo⟩ := min_item nz
  have pp := all p (by rw [e];simp)
  have r (i) (hi : i ∈ R) : 2 ≤ i := all i (by rw [e];simp [hi])
  rw [e,weight_cons] at one
  by_cases er : R = 0
  · rw [er] at one
    simp only [weight,Multiset.sum_zero,Multiset.card_zero] at one
    have := width p (by rw [e];simp);omega
  · have enough : 1 ≤ R.card := by
      by_contra! bad; exact er (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨q,T,u,_⟩ := min_item enough
    have qm : q ∈ R := by rw [u];simp
    have pq := lo q (by rw [e];simp [qm])
    have le := card_cost r
    have ql : q ≤ R.sum := by rw [u,Multiset.sum_cons]; omega
    have := width p (by rw [e];simp)
    apply (poorA ⟨p,R,e,pp,?_,q,qm,pq⟩).elim
    unfold surplus
    unfold weight at one
    omega

lemma source_small (h : Worst c s P B) (pb : 1 ≤ b) (hs : k+2*b ≤ s)
    (margin : 2*b+5 ≤ s) (cs : c+b=2*s) (z : units c B=0)
    (width : Fits k P) (empty : ∀ A ∈ P, Rich b A → units c A=0)
    (tw : P.sum.count 1 ≤ amount c P) : ∃ A ∈ P, 2 ≤ units c A := by
  by_contra! small
  have all (X : Pool) (sub : ∀ A ∈ X, A ∈ P) : amount c X ≤ X.sum.count 1 := by
    induction X using Multiset.induction_on with
    | empty => simp [amount]
    | cons A X ih =>
      have ha := sub A (by simp)
      have le : units c A ≤ A.count 1 := by
        have := small A ha
        by_cases u : units c A = 1
        · rw [u]
          apply unit_needs_two pb hs margin cs (h.best.ok _ ha) u _ (inside width ha)
          intro rich
          have := empty A ha rich;omega
        · omega
      have := ih (fun Y hy => sub Y (by simp [hy]))
      have e : amount c (A ::ₘ X) = units c A + amount c X := by simp [amount]
      rw [e,Multiset.sum_cons,Multiset.count_add];omega
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem h.mem
  have := all X fun Y hy => by rw [e];simp [hy]
  obtain ⟨T,t⟩ := spare_twos (j:=1) h cs (by omega) (by omega)
  have ht := Multiset.count_pos.mpr (show 1 ∈ B by rw [t];simp [twos])
  have ex : amount c P = units c B + amount c X := by simp [amount,e]
  rw [ex,e,Multiset.sum_cons,Multiset.count_add] at tw
  omega

theorem repair (pb : 1 ≤ b) (hs : k+2*b ≤ s) (margin : 2*b+5 ≤ s)
    (kn : 2*k+2+b ≤ s) (cs : c+b=2*s)
    (width : Fits k P) (h : Best c s P)
    (avg : (6*s-2*b)*P.card ≤ charge raw P.sum)
    (price : s*P.card ≤ charge index P.sum)
    (tw : P.sum.count 1 ≤ amount c P) : ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  obtain ⟨Q,C,card,cover,w⟩ := worst_exists h hb bad
  have wq : Fits k Q := by unfold Fits;rw [cover];exact width
  have few : units c C ≤ 1 := by
    by_contra! many
    exact no_regular pb cs margin kn wq w.best (by rw [card,cover];exact avg) w.mem w.bad many
  obtain ⟨D,hd,hdon⟩ := rich pb (by omega) (by omega) wq w.best w.mem (poor_bad w cs few)
    (by rw [card,cover];exact price)
  have bound (p : ℕ) (R : Bag) (v : p ::ₘ R ∈ Q) : p+2*b ≤ s := by
    have := inside wq v p (by simp);omega
  have tzero (D) (v : D ∈ Q) (richD : Rich b D) : units c D=0 := by
    obtain ⟨p,R,rfl,pp,u,part⟩ := richD
    exact (rigid_small w (bound p R v) cs few v pp u part).2.1
  obtain ⟨p,R,e,pp,u,part⟩ := hdon
  subst D
  have z := (rigid_small w (bound p R hd) cs few hd pp u part).1
  have h1 := total_units h
  have h2 := total_units w.best
  rw [cover,card] at h2
  obtain ⟨A,ha,aa⟩ := source_small w pb hs margin cs z wq tzero (by rw [cover];omega)
  exact three_small w (bound p R hd) cs z hd pp u part ha aa
end Savings.Support

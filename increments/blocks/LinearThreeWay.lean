import LinearSupply
/-!
Three simultaneous exchanges eliminating the case of no ones.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet #3265117.
-/
namespace Savings.Linear
open Savings.Odd (twos twos_weight twos_sum twos_pos)
variable {b s c p : ℕ} {A B D R : Bag} {P : Pool}

lemma three_way (h : Worst c s P B) (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s)
    (z : units c B = 0) (don : p ::ₘ R ∈ P) (pp : 2 ≤ p)
    (budget : b ≤ surplus R) (partner : ∃ q ∈ R, p ≤ q)
    (ha : A ∈ P) (aa : 2 ≤ units c A) : False := by
  obtain ⟨_,tz,even,save⟩ := rigid h pb hs cs (by omega) don pp budget partner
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

theorem growing_repair (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s) (h : Best c s P)
    (fees : ∀ u, (6*s-2*b)*P.card ≤ charge (costAt s b u) P.sum)
    (price : s*P.card ≤ charge (pay s b) P.sum)
    (tw : P.sum.count 1 ≤ amount c P)
    (high : P.sum.count (c-2) ≤ P.sum.count (c-3)) :
    ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  obtain ⟨Q,C,card,cover,w⟩ := worst_exists h hb bad
  have post : ∀ u, (6*s-2*b)*Q.card ≤ charge (costAt s b u) Q.sum :=
    fun u => by rw [card,cover];exact fees u
  have chargeQ : s*Q.card ≤ charge (pay s b) Q.sum := by rw [card,cover];exact price
  have few : units c C ≤ 1 := by
    by_contra! many
    exact no_regular pb hs cs w.best post w.mem w.bad many
  have low := poor_bad w cs few
  obtain ⟨D,hd,hdon⟩ := donor pb hs w.best w.mem low chargeQ
  have tzero (D) (v : D ∈ Q) (rich : Rich b D) : units c D=0 := by
    obtain ⟨p,R,rfl,pp,u,part⟩ := rich
    exact (rigid w pb hs cs few v pp u part).2.1
  obtain ⟨p,R,e,pp,u,part⟩ := hdon
  subst D
  have z := (rigid w pb hs cs few hd pp u part).1
  have unit_sum (L : Pool) (ok : ∀ X ∈ L, Legal c X) :
      amount c L + weight L.sum = c*L.card := by
    induction L using Multiset.induction_on with
    | empty => simp [amount,weight]
    | cons X L ih =>
      have le := (ok X (by simp)).cap
      have l := ih (fun Y hy => ok Y (by simp [hy]))
      have e : amount c (X ::ₘ L) = units c X + amount c L := by simp [amount]
      rw [e,Multiset.sum_cons,weight_add,Multiset.card_cons,Nat.mul_succ]
      unfold units;omega
  have h1 := unit_sum P h.ok
  have h2 := unit_sum Q w.best.ok
  rw [cover,card] at h2
  obtain ⟨A,ha,aa⟩ := source w pb hs cs z tzero (by rw [cover];omega) (by rw [cover];exact high)
  exact three_way w pb hs cs z hd pp u part ha aa
end Savings.Linear

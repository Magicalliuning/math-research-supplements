import Layers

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

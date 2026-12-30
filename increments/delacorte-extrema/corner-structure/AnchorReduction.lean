import AnchorFormula
import ThreeCorners

namespace AnchorFormula
open Finset DelacorteRadialBound PrimeExchange

def reference (q : Layout) := q 59=B ∧ q 71=A ∧ q 79=C
def same (q r : Layout) := ∀ x ∈ rest, q x = r x

theorem standard : ordering 71 79 59 := by unfold ordering marks; decide +kernel

theorem relocate (q : Layout) {i j k u v w : I} (h : ordering i j k)
    (a : q i = A) (b : q j = C) (c : q k = B) (d : ordering u v w) :
    ∃ r : Layout, r u=A ∧ r v=C ∧ r w=B ∧ same q r := by
  let f (x : I) := if x=u then i else if x=v then j else if x=w then k else x
  have fu : f u = i := by simp [f]
  have fv : f v = j := by simp [f,d.1.symm]
  have fw : f w = k := by simp [f,d.2.1.symm,d.2.2.1.symm]
  have fe (x : I) (e : x ∉ marks) : f x = x := by
    rw [← d.2.2.2,mem_insert,mem_insert,mem_singleton] at e
    push Not at e
    simp only [f,if_neg e.1,if_neg e.2.1,if_neg e.2.2]
  have sur : Function.Surjective f := by
    intro x
    by_cases e : x ∈ marks
    · rw [← h.2.2.2,mem_insert,mem_insert,mem_singleton] at e
      rcases e with rfl|rfl|rfl
      · exact ⟨u,fu⟩
      · exact ⟨v,fv⟩
      · exact ⟨w,fw⟩
    exact ⟨x,fe x e⟩
  let g := Equiv.ofBijective f (Fintype.bijective_iff_surjective_and_card f |>.mpr ⟨sur,rfl⟩)
  refine ⟨g.trans q,?_,?_,?_,?_⟩
  · change q (f u) = A;rw [fu,a]
  · change q (f v) = C;rw [fv,b]
  · change q (f w) = B;rw [fw,c]
  intro x hx
  change q x = q (f x)
  rw [fe x (mem_sdiff.mp hx).2]

theorem common_same {q r : Layout} (e : same q r) : common q = common r := by
  unfold common
  have d : (∑ x ∈ rest, ∑ y ∈ rest, edge q x y) = ∑ x ∈ rest, ∑ y ∈ rest, edge r x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    unfold edge;rw [e x hx,e y hy]
  have f : (∑ x ∈ rest, ∑ i ∈ marks, markSum q x i) = ∑ x ∈ rest, ∑ i ∈ marks, markSum r x i := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun i _ => ?_
    unfold markSum;rw [e x hx]
  rw [d,f]

theorem bonus_same {q r : Layout} (e : same q r) (i j : I) :
    bonus q i j = bonus r i j := by
  have p : column q i = column r i := by
    exact sum_congr rfl fun x hx => by rw [e x hx]
  have k : row q j = row r j := by
    exact sum_congr rfl fun x hx => by rw [e x hx]
  unfold bonus;rw [p,k]

def six (q : Layout) (T : ℕ) :=
  ∀ i j k, ordering i j k → common q + 32 * bonus q i j ≤ 2*(T:ℤ)

theorem all_pass {q : Layout} (h : reference q) (T : ℕ)
    (pass : ∀ r : Layout, siteScore r ≤ T) : six q T := by
  intro i j k t
  obtain ⟨r,a,b,c,e⟩ := relocate q standard h.2.1 h.2.2 h.1 t
  rw [common_same e,bonus_same e,← formula r t a b c]
  have := pass r
  omega

theorem check_one (q : Layout) {i j k : I} (t : ordering i j k)
    (a : q i=A) (b : q j=C) (c : q k=B) {T : ℕ}
    (test : ∀ r, reference r → six r T) : siteScore q ≤ T := by
  obtain ⟨r,x,y,z,e⟩ := relocate q t a b c standard
  have v := test r ⟨z,x,y⟩ i j k t
  rw [← common_same e,← bonus_same e,← formula q t a b c] at v
  omega

theorem six_iff :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔ ∀ q, reference q → six q 298864 := by
  constructor
  · intro bound q ref
    apply all_pass ref
    intro b
    let σ : Equiv.Perm S := b.symm.trans (finProdFinEquiv (m:=9) (n:=9)).symm
    have eq : siteScore b = OMA.S_oeis_a261177.val 9
        (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [eq]
    exact le_trans (le_sup (f:=fun g : Equiv.Perm S =>
      OMA.S_oeis_a261177.val 9 (fun p => (finProdFinEquiv (g p)).val+1)) (mem_univ σ)) bound
  intro test
  apply Nine.three.mpr
  rintro q ⟨a,⟨b,c|c⟩|⟨b,c⟩⟩
  · exact check_one q standard b c a test
  · let r := q.trans (Nine.place (0,8))
    have eq : siteScore r = siteScore q := Nine.kept _ (Nine.iso _) _
    have u : r 59=A := by unfold r;rw [Equiv.trans_apply,a];rfl
    have v : r 79=C := by unfold r;rw [Equiv.trans_apply,c];rfl
    have w : r 71=B := by unfold r;rw [Equiv.trans_apply,b];rfl
    rw [← eq]
    exact check_one r (by unfold ordering marks;decide) u v w test
  · let r := q.trans (Nine.place (0,8))
    have eq : siteScore r = siteScore q := Nine.kept _ (Nine.iso _) _
    have u : r 59=A := by unfold r;rw [Equiv.trans_apply,a];rfl
    have v : r 71=C := by unfold r;rw [Equiv.trans_apply,b];rfl
    have w : r 79=B := by unfold r;rw [Equiv.trans_apply,c];rfl
    rw [← eq]
    exact check_one r (by unfold ordering marks;decide) u v w test

end AnchorFormula
#check AnchorFormula.six_iff
#print axioms AnchorFormula.relocate
#print axioms AnchorFormula.six_iff

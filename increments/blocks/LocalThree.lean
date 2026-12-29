import Narrow
open Finset BlockRepair
namespace ThreeLevels

set_option maxHeartbeats 2400000 in
lemma patch (t : ℕ) (M : ℕ)
    (a b : ℕ) (x y u : ℕ → ℕ) (ab : a < b)
    (hx : (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j))
    (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j))
    (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j))
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (bd : ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) ≤ ∑ i ∈ Ico a k, (t+i))
    (cover : ∀ i j, a ≤ i → i ≤ j → j < b →
      (∀ k, i < k → k ≤ j →
        (∑ v ∈ Ico a k, (x v + y v + u v)) < ∑ v ∈ Ico a k, (t+v)) →
      y j ≤ y i + 2 ∨ x j ≤ x i + 2)
    (bound : (∑ i ∈ Ico a b, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) ≤ M) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, a ≤ i → i ≤ j → j < b → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, a ≤ k → k ≤ b →
        (∑ i ∈ Ico a k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) ∧
      (u (b-1) ≤ u a + 1 → ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i) := by
  induction M using Nat.strong_induction_on generalizing a b x y u with
  | h M ih =>
    by_cases hcut : ∃ c, a < c ∧ c < b ∧ (∑ i ∈ Ico a c, (x i + y i + u i)) = ∑ i ∈ Ico a c, (t+i)
    · obtain ⟨c,ac,cb,hc⟩ := hcut
      rw [split_sum _ ac.le cb.le] at bound
      have el := lower ac x y u
      have er := lower cb x y u
      have bl : (∑ i ∈ Ico a c, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) < M := by omega
      have br : (∑ i ∈ Ico c b, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) < M := by omega
      have left := ih _ bl a c x y u ac
        (fun i j ai ij jc => hx i j ai ij (jc.trans cb))
        (fun i j ai ij jc => hy i j ai ij (jc.trans cb))
        (fun i j ai ij jc => hu i j ai ij (jc.trans cb))
        hc (fun k ak kc => bd k ak (kc.trans cb.le))
        (fun i j ai ij jc h => cover i j ai ij (jc.trans cb) h) le_rfl
      have right := ih _ br c b x y u cb
        (fun i j ci ij jb => hx i j (ac.le.trans ci) ij jb)
        (fun i j ci ij jb => hy i j (ac.le.trans ci) ij jb)
        (fun i j ci ij jb => hu i j (ac.le.trans ci) ij jb)
        (by
          rw [split_sum _ ac.le cb.le,split_sum (fun i => t+i) ac.le cb.le,hc] at tot
          exact Nat.add_left_cancel tot)
        (by
          intro k ck kb
          have e := bd k (ac.le.trans ck) kb
          rw [split_sum _ ac.le ck,split_sum (fun i => t+i) ac.le ck,hc] at e
          exact Nat.le_of_add_le_add_left e)
        (by
          intro i j ci ij jb f
          apply cover i j (by omega) ij jb
          intro k ik kj
          have ck : c ≤ k := by omega
          rw [split_sum _ ac.le ck,split_sum (fun v => t+v) ac.le ck,hc]
          exact Nat.add_lt_add_left (f k ik kj) _) le_rfl
      exact join ac cb hc hx hy hu left right
    have strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i) := by
      intro k ak kb
      exact lt_of_le_of_ne (bd k ak.le kb.le) (fun e => hcut ⟨k,ak,kb,e⟩)
    by_cases small : u (b-1) ≤ u a + 1
    · apply from_exact hu small
      by_cases hab : a+1 < b
      · have choice := cover a (b-1) le_rfl (by omega) (by omega)
          (fun k ak kb => strict k ak (by omega))
        rcases choice with ny|nx
        · exact strict_three hab hx hy hu ny small tot strict
        · have tt : (∑ i ∈ Ico a b, (y i + x i + u i)) = ∑ i ∈ Ico a b, (t+i) := by
            simpa only [add_comm (y _) (x _)] using tot
          obtain ⟨p,q,off,ex⟩ := strict_three hab hy hx hu nx small tt
            (by simpa only [add_comm (y _) (x _)] using strict)
          refine ⟨q,p,fun i hi => (off i hi).symm,fun i ai ib => ?_⟩
          rw [add_comm (x _) (y _)]
          exact ex i ai ib
      · have eb : b = a+1 := by omega
        subst b
        simp at tot
        refine ⟨Equiv.refl ℕ,Equiv.refl ℕ,fun _ _ => ⟨rfl,rfl⟩,?_⟩
        intro i ai ib
        have : i = a := by omega
        subst i; exact tot
    · obtain ⟨l,r,g,al,lr,rb,_,_,he,hm,_,en⟩ :=
        smooth ab u hu (by omega)
      obtain ⟨hfull,hd⟩ := delta al lr rb he
      have full : (∑ i ∈ Ico a b, (x i + y i + g i)) = ∑ i ∈ Ico a b, (t+i) := by
        simp only [sum_add_distrib] at tot ⊢
        rwa [hfull]
      have pre : ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (x i + y i + g i)) ≤ ∑ i ∈ Ico a k, (t+i) := by
        intro k ak kb
        rcases ak.eq_or_lt with h|h
        · subst k; simp
        rcases kb.eq_or_lt with e|e
        · subst k; exact full.le
        have s := strict k h e
        have d := (hd k).2
        simp only [sum_add_distrib] at s ⊢
        omega
      have em : (∑ i ∈ Ico a b, ((x i)^2 + (y i)^2 + (g i)^2 + 1)) < M := by
        simp only [sum_add_distrib] at bound ⊢
        omega
      obtain ⟨p,q,off,gap,pb,_⟩ := ih _ em a b x y g ab hx hy hm full pre
        (by
          intro i j ai ij jb f
          apply cover i j ai ij jb
          intro k ik kj
          have st := f k ik kj
          have le := (hd k).1
          simp only [sum_add_distrib] at st ⊢
          omega) le_rfl
      refine ⟨p,q,off,gap,?_,fun hh => (small hh).elim⟩
      intro k ak kb
      have h := pb k ak kb
      have le := (hd k).1
      simp only [sum_add_distrib] at h ⊢
      omega

/-- On each interval between tight prefixes it suffices for one of the two
columns to have span at most two. The narrow column may change between intervals. -/
theorem local_three :
  ∀ m t : ℕ, 1 ≤ m → ∀ a b u : Fin m → ℕ,
    (∀ i j, i ≤ j → a i ≤ a j ∧ a j + i.val ≤ a i + j.val) →
    (∀ i j, i ≤ j → b i ≤ b j ∧ b j + i.val ≤ b i + j.val) →
    Monotone u →
    (∑ i, (a i + b i + u i)) = ∑ i : Fin m, (t+i.val) →
    (∀ k : ℕ, (∑ i : Fin m with i.val < k, (a i + b i + u i)) ≤
      ∑ i : Fin m with i.val < k, (t+i.val)) →
    (∀ i j : Fin m, i ≤ j →
        (∀ k : ℕ, i.val < k → k ≤ j.val →
          (∑ v : Fin m with v.val < k, (a v + b v + u v)) <
            ∑ v : Fin m with v.val < k, (t+v.val)) →
        b j ≤ b i + 2 ∨ a j ≤ a i + 2) →
    ∃ p q : Equiv.Perm (Fin m),
      let z := fun i => a (p i) + b (q i)
      (∀ i j, i ≤ j → z i ≤ z j ∧ z j + i.val ≤ z i + j.val) ∧
      ∀ k : ℕ, (∑ i : Fin m with i.val < k, (z i + u i)) ≤
        ∑ i : Fin m with i.val < k, (t+i.val) := by
  intro m t hm x y u hx hy hu total front cover
  let X (i : ℕ) := if h : i < m then x ⟨i,h⟩ else 0
  let Y (i : ℕ) := if h : i < m then y ⟨i,h⟩ else 0
  let U (i : ℕ) := if h : i < m then u ⟨i,h⟩ else 0
  have xe (i : Fin m) : X i.val = x i := by simp [X]
  have ye (i : Fin m) : Y i.val = y i := by simp [Y]
  have ue (i : Fin m) : U i.val = u i := by simp [U]
  have xs : ∀ i j, 0 ≤ i → i ≤ j → j < m → X i ≤ X j ∧ X j + i ≤ X i + j := by
    intro i j _ ij jm
    have w := hx ⟨i,ij.trans_lt jm⟩ ⟨j,jm⟩ ij
    simpa only [X,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have ys : ∀ i j, 0 ≤ i → i ≤ j → j < m → Y i ≤ Y j ∧ Y j + i ≤ Y i + j := by
    intro i j _ ij jm
    have w := hy ⟨i,ij.trans_lt jm⟩ ⟨j,jm⟩ ij
    simpa only [Y,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have us : ∀ i j, 0 ≤ i → i ≤ j → j < m → U i ≤ U j := by
    intro i j _ ij jm
    have w := hu (show (⟨i,ij.trans_lt jm⟩ : Fin m) ≤ ⟨j,jm⟩ from ij)
    simpa only [U,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have tot : (∑ i ∈ Ico 0 m, (X i + Y i + U i)) = ∑ i ∈ Ico 0 m, (t+i) := by
    rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [xe,ye,ue] using total
  have pre : ∀ k, 0 ≤ k → k ≤ m →
      (∑ i ∈ Ico 0 k, (X i + Y i + U i)) ≤ ∑ i ∈ Ico 0 k, (t+i) := by
    intro k _ km
    rw [← fin_pre _ km,← fin_pre _ km]
    simpa only [xe,ye,ue] using front k
  have cov : ∀ i j, 0 ≤ i → i ≤ j → j < m →
      (∀ k, i < k → k ≤ j →
        (∑ v ∈ Ico 0 k, (X v + Y v + U v)) < ∑ v ∈ Ico 0 k, (t+v)) →
      Y j ≤ Y i + 2 ∨ X j ≤ X i + 2 := by
    intro i j _ ij jm strict
    have h := cover ⟨i,ij.trans_lt jm⟩ ⟨j,jm⟩ ij (by
      intro k ik kj
      have km : k ≤ m := kj.trans jm.le
      have w := strict k ik kj
      rw [← fin_pre _ km,← fin_pre _ km] at w
      simpa only [xe,ye,ue] using w)
    simpa only [Y,X,dif_pos jm,dif_pos (ij.trans_lt jm)] using h
  obtain ⟨p,q,out,gap,pb,_⟩ := patch t _ 0 m X Y U hm xs ys us tot pre cov le_rfl
  obtain ⟨P,ep⟩ := restr p fun i hi => (out i hi).1
  obtain ⟨Q,eq⟩ := restr q fun i hi => (out i hi).2
  have xp (i : Fin m) : X (p i.val) = x (P i) := by rw [← ep,xe]
  have yq (i : Fin m) : Y (q i.val) = y (Q i) := by rw [← eq,ye]
  refine ⟨P,Q,?_,?_⟩
  · intro i j ij
    simpa only [xp,yq] using gap i.val j.val (Nat.zero_le _) ij j.isLt
  · intro k
    let l := min k m
    have lm : l ≤ m := min_le_right _ _
    have f : (univ.filter fun i : Fin m => i.val < k) =
        (univ.filter fun i : Fin m => i.val < l) := by
      ext i; simp [l]
    have w := pb l (Nat.zero_le _) lm
    rw [← fin_pre _ lm,← fin_pre _ lm] at w
    dsimp only
    rw [f]
    simpa only [xp,yq,ue] using w

end ThreeLevels

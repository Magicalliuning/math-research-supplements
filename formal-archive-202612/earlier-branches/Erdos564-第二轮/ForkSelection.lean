import PairStabilization
import OneFork
import FanAssembly

/-! The whole single-fork selection from good children. P u is the
finite type of allowed final paths through child u. In a later round f,
T f b compares the projections of paths at the two endpoints. -/

namespace ForkSelection
open Finset Function

variable {m : ℕ} [NeZero m] {V : Type*} [Fintype V]
  {P : V → Type*} [∀ u, Fintype (P u)] [∀ u, Nonempty (P u)]

theorem select_fork (two : 2 ≤ m)
    (K : V → V → V → Bool) (swap : ∀ x y z, K x y z = K y x z)
    (rot : ∀ x y z, K x y z = K y z x)
    (g : V → V → Bool) (sym : ∀ x y, g x y = g y x)
    (T : Fin m → Bool → ∀ u v, P u → P v → Bool)
    (F : Finset (Fin m))
    (opp : ∀ f ∈ F, ∀ b u v p q, u ≠ v → T f b u v p q ≠ T f b v u q p)
    (room : 2^((2^(20*m))*(2^(20*m))) ≤ Fintype.card V) :
    ∃ (a : Fin m → V) (c b : Bool) (S : Finset (Fin m))
      (p : ∀ i, P (a i)) (R : Finset (P (a 0))),
      Injective a ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → K (a i) (a j) (a k) = c) ∧
      (∀ i j, i ≠ j → g (a i) (a j) = b) ∧ S ⊆ F ∧ F.card ≤ 2*S.card ∧
      R.Nonempty ∧ Fintype.card (P (a 0)) ≤ ((2^(20*m))^m * 2^m) * R.card ∧
      ∀ z ∈ R, ∀ i, i ≠ 0 → ∀ f ∈ S, T f b (a 0) (a i) z (p i) = c := by
  classical
  let M := 2^(20*m)
  obtain ⟨u,inj,_,e,stable⟩ := PairStabilization.canonical K M univ
    (by rw [card_univ]; exact room)
  let E := fun i j => (e (min i j) (max i j), g (u i) (u j))
  have flip (i j) : E i j = E j i := by
    unfold E
    rw [min_comm, max_comm, sym]
  let B (i j : Fin M) (p : P (u i)) (q : P (u j)) :=
    F.filter (fun f => T f (E i j).2 (u i) (u j) p q = (E i j).1)
  have part (i j) (p : P (u i)) (q : P (u j)) (ne : i ≠ j) :
      (B i j p q).card + (B j i q p).card = F.card := by
    let win := fun f => T f (E i j).2 (u i) (u j) p q = (E i j).1
    have compl : B j i q p = F.filter (fun f => ¬ win f) := by
      unfold B win
      rw [flip j i]
      apply filter_congr
      intro f hf
      have h := opp f hf (E i j).2 (u i) (u j) p q (inj.ne ne)
      generalize T f (E i j).2 (u i) (u j) p q = d at *
      generalize T f (E i j).2 (u j) (u i) q p = d' at *
      cases d <;> cases d' <;> cases (E i j).1 <;> simp_all only [Bool.false_eq_true,
        Bool.true_eq_false, not_true_eq_false, not_false_eq_true, ne_eq]
    rw [compl]
    exact card_filter_add_card_filter_not win
  obtain ⟨a,S,p,R,ha,⟨key,mono⟩,sub,big,ne,size,good⟩ :=
    OneFork.fork (P := fun i => P (u i)) two E flip B F
      (fun _ _ _ _ _ => filter_subset _ _) part (by rw [Fintype.card_fin])
  have tri : FanAssembly.Mono (fun i j k => K (u (a i)) (u (a j)) (u (a k)))
      univ key.1 := by
    refine FanAssembly.sorted (fun i j k => K (u (a i)) (u (a j)) (u (a k)))
      (fun i => (a i).val) univ key.1 (fun _ _ _ => swap _ _ _)
      (fun _ _ _ => rot _ _ _) ?_
    intro i _ j _ k _ ij _ jk hij hjk
    have lt : a i < a j := lt_of_le_of_ne (show a i ≤ a j from hij) (ha.ne ij)
    have lt' : a j < a k := lt_of_le_of_ne (show a j ≤ a k from hjk) (ha.ne jk)
    rw [stable _ _ _ lt lt']
    have eq := congrArg Prod.fst (mono i j ij)
    simpa [E,min_eq_left lt.le,max_eq_right lt.le] using eq
  refine ⟨fun i => u (a i),key.1,key.2,S,fun i => p (a i),R,inj.comp ha,
    fun i j k => tri i (mem_univ _) j (mem_univ _) k (mem_univ _),
    fun i j h => congrArg Prod.snd (mono i j h),sub,big,ne,?_,?_⟩
  · rw [Fintype.card_fin] at size
    exact size
  · intro z hz i hi f hf
    have card := good z hz i hi
    rw [← card] at hf
    have eq := (mem_filter.mp hf).2
    rw [mono 0 i (Ne.symm hi)] at eq
    exact eq

#print axioms select_fork
end ForkSelection

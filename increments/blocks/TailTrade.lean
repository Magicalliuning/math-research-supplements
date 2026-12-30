import BalanceLengths
/-!
A local version of BlockTrade.balance. The relevant cap on a move is
the largest label in the receiving row. Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset
variable {m n t c z : ℕ} {stock : Bag}

def spill (t : ℕ) : Bag →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun v => v-t))

lemma above_spill (t : ℕ) (A : Bag) (v : ℕ) (hv : v ∈ A) : v ≤ t+spill t A := by
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hv
  have one : spill t {v} = v-t := by
    change (({v} : Bag).map (fun x => x-t)).sum = _
    simp
  rw [e,← Multiset.singleton_add,map_add,one]
  omega

private lemma alter {M : Type} [AddCommMonoid M]
    (F G : Fin m → Bag) (φ : Bag → M) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → G k=F k) :
    (∑ k, φ (G k)) + φ (F i) + φ (F j) = (∑ k, φ (F k)) + φ (G i) + φ (G j) := by
  have term (k : Fin m) :
      φ (G k) + (if k=i then φ (F i) else 0) + (if k=j then φ (F j) else 0) =
      φ (F k) + (if k=i then φ (G i) else 0) + (if k=j then φ (G j) else 0) := by
    by_cases ki : k=i
    · subst k;simp [ne, add_comm]
    by_cases kj : k=j
    · subst k;simp [ne.symm, add_comm]
    simp [ki,kj,same k ki kj]
  simpa [sum_add_distrib] using
    sum_congr (s₁:=univ) rfl fun k _ => term k

/-- This uses no monotonicity assumption. -/
theorem adaptive (pt : 0 < t) (pos : ∀ x ∈ stock, 1 ≤ x)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧
      ∀ i j, (G i).card < (G j).card+t+spill t (G j) := by
  classical
  let energy (G : Fin m → Bag) := ∑ i, (G i).card^2
  let h := fun t => ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧
    ∑ i, G i=stock ∧ energy G=t
  have ex : ∃ t, h t := ⟨_,F,wt,tot,rfl⟩
  obtain ⟨G,vals,all,mg⟩ := Nat.find_spec ex
  refine ⟨G,vals,all,?_⟩
  intro i j
  by_contra! bad
  have ne : i ≠ j := by intro e;subst i;omega
  have inside (l) (v) (hv : v ∈ G l) : 1 ≤ v := by
    apply pos
    rw [← all];exact Multiset.mem_sum.mpr ⟨l,mem_univ _,hv⟩
  obtain ⟨X,U,Y,V,gi,gj,eq,gain,lim,nz⟩ :=
    trade (K:=t+spill t (G j)) (by omega) ((vals i).trans (vals j).symm) (by omega)
      (inside i) (above_spill t (G j))
  let A := Y+U
  let B := X+V
  let H := fun k => if k=i then A else if k=j then B else G k
  have hi : H i=A := by simp [H]
  have hj : H j=B := by simp [H,ne.symm]
  have same (k) (ki : k ≠ i) (kj : k ≠ j) : H k=G k := by simp [H,ki,kj]
  have conserve : G i + G j = A+B := by unfold A B;rw [gi,gj];ac_rfl
  have hsum : ∑ k, H k=stock := by
    have t := alter G H id i j ne same
    simp only [id_eq,hi,hj,all,add_assoc,conserve] at t
    exact add_right_cancel t
  have hwt (k) : (H k).sum=c := by
    by_cases ki : k=i
    · subst k;rw [hi,← vals i,gi,Multiset.sum_add,Multiset.sum_add,eq]
    by_cases kj : k=j
    · subst k;rw [hj,← vals j,gj,Multiset.sum_add,Multiset.sum_add,← eq]
    rw [same _ ki kj,vals]
  have low := Nat.find_min' ex (m:=energy H) ⟨H,hwt,hsum,rfl⟩
  rw [← mg] at low
  have t := alter G H (fun R => R.card ^ 2) i j ne same
  rw [hi,hj] at t
  unfold energy at low
  have best : (G i).card^2+(G j).card^2 ≤ A.card^2+B.card^2 := by omega
  have gap : U.card > V.card := by
    rw [gj] at lim
    rw [gi,gj,Multiset.card_add,Multiset.card_add] at bad;omega
  unfold A B at best
  rw [gi,gj,Multiset.card_add,Multiset.card_add,Multiset.card_add,Multiset.card_add] at best
  have p := Nat.mul_pos (show 0<X.card-Y.card by omega) (show 0<U.card-V.card by omega)
  have e1 : X.card-Y.card+Y.card=X.card := by omega
  have e2 : U.card-V.card+V.card=U.card := by omega
  nlinarith only [best,p,congrArg (fun d => d*(U.card-V.card)) e1,
    congrArg (fun d => X.card*d) e2,congrArg (fun d => Y.card*d) e2]

/-- A sufficient zero allowance expressed by one scalar threshold.
If t is a maximum, the tail term vanishes, recovering the uniform bound. -/
theorem tail_lengths (pt : 0<t) (pos : ∀ x ∈ stock, 1≤x)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock)
    (mass : stock.card+z=n*m) (room : t*m+spill t stock < z+2*m) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧ ∀ i, (G i).card≤n := by
  obtain ⟨G,wg,eg,d⟩ := adaptive pt pos F wt tot
  refine ⟨G,wg,eg,?_⟩
  intro i
  by_contra! long
  have all (j : Fin m) (_ : j ∈ univ) :
      n+2 ≤ (G j).card+t+spill t (G j) := by have := d i j;omega
  have h := sum_le_sum all
  have left : (∑ _i : Fin m, (n+2)) = n*m+2*m := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm m,Nat.add_mul]
  have right : (∑ j : Fin m, ((G j).card+t+spill t (G j))) =
      stock.card+t*m+spill t stock := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← Multiset.card_sum,← map_sum,eg,mul_comm m t]
  rw [left,right] at h
  omega
end BlockTrade

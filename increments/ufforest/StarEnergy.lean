import StarLink
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b c d : V}

noncomputable def energy (L : Finset (V × V)) (T : V → V → ℤ) : ℤ :=
  ∑ e ∈ L, (T e.2 e.2 + ∑ k ∈ L, T e.2 k.2)

lemma countIdentity (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B)
    (hp : 0 < Z (insert s(a,b) P) B) :
    Z P B + energy (ports P B a) (link P B a b) =
      (1 + ((ports P B a).card : ℤ)) * Z (insert s(a,b) P) B := by
  have hi : a ∉ ({b} : Finset V) := by simp [hab]
  have h : 0 < (data P B).A {b} a := by
    rw [(data P B).fresh _ _ hi,markedZ hd hab he]
    exact hp
  have eq := (data P B).expand {b} a hi h
  rw [unmarkedZ b hd,markedZ hd hab he] at eq
  rw [eq,add_assoc]
  unfold energy
  change Z (insert s(a,b) P) B + ((∑ e ∈ ports P B a, _) + ∑ e ∈ ports P B a, _) = _
  rw [← Finset.sum_add_distrib,add_mul,one_mul]
  congr 1
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he' => ?_
  rw [selfLink,tieSum hab (portMem.mp he').2.2]
  ring

omit [Fintype V] [DecidableEq V] in
lemma pinnedSame (h : ¬(fromEdgeSet P).Reachable a c)
    (k : ¬(fromEdgeSet P).Reachable a d) (hcd : c ≠ d) (z : V) :
    (fromEdgeSet (insert s(c,d) P)).Reachable a z ↔ (fromEdgeSet P).Reachable a z := by
  rw [reachAdd _ _ _ _ _ hcd]
  simp [h,k]

lemma samePorts (h : ¬(fromEdgeSet P).Reachable a c)
    (k : ¬(fromEdgeSet P).Reachable a d) (hcd : c ≠ d) (B : Edges V) :
    ports (insert s(c,d) P) B a = ports P B a := by
  ext e
  rw [portMem,portMem,pinnedSame h k hcd,pinnedSame h k hcd]

noncomputable def gain (P B : Edges V) (a b c d x y : V) :=
  Z (insert s(a,b) P) B * link (insert s(c,d) P) B a b x y -
    Z (insert s(a,b) (insert s(c,d) P)) B * link P B a b x y

omit [Fintype V] [DecidableEq V] in
lemma energy_sub (L : Finset (V × V)) (T U : V → V → ℤ) (r s : ℤ) :
    energy L (fun x y => r*T x y - s*U x y) = r*energy L T - s*energy L U := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

theorem exactGain (hd : Disjoint P B) (hab : a ≠ b) (hcd : c ≠ d)
    (he : s(a,b) ∉ P ∪ B) (hf : s(c,d) ∉ P ∪ B) (hne : s(a,b) ≠ s(c,d))
    (hac : ¬(fromEdgeSet P).Reachable a c) (had : ¬(fromEdgeSet P).Reachable a d)
    (ha : 0 < Z (insert s(a,b) P) B)
    (hu : 0 < Z (insert s(a,b) (insert s(c,d) P)) B) :
    energy (ports P B a) (gain P B a b c d) =
      Z P B * Z (insert s(a,b) (insert s(c,d) P)) B -
      Z (insert s(a,b) P) B * Z (insert s(c,d) P) B := by
  have hd' := Set.disjoint_insert_left.mpr ⟨(show s(c,d) ∉ B from fun k => hf (Or.inr k)),hd⟩
  have he' : s(a,b) ∉ insert s(c,d) P ∪ B := by rw [Set.insert_union]; simp [hne,he]
  have r := countIdentity hd hab he ha
  have s := countIdentity hd' hab he' hu
  rw [samePorts hac had hcd] at s
  unfold gain
  rw [energy_sub]
  linarith only [congrArg (fun z => z * Z (insert s(a,b) P) B) s,
    congrArg (fun z => z * Z (insert s(a,b) (insert s(c,d) P)) B) r]

end ForestStar

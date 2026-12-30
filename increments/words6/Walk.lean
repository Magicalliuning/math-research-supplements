import Canon

namespace Words6

structure Step where
  m : Mask
  bad : ℕ
  keep : ℕ
  col : ℕ

def walk : List Step → ℕ → ℕ → ℕ → Bool
  | [], _, _, u => u != 0
  | a::t, k, swaps, u =>
    if k == 0 then u != 0 else
    ((swaps &&& a.bad != 0) || walk t (k-1) (swaps &&& a.keep) (u &&& a.col)) &&
      walk t k swaps u

def ValidSteps (T : Table) (ps : Fin 15 → Label) : List Mask → List Step → Prop
  | _, [] => True
  | pre, a::t =>
    a.col = T a.m ∧ a.m ∉ pre ∧
    (∀ i : Fin 15, (a.bad.testBit i.val → rename (ps i) a.m ∈ pre) ∧
      (a.keep.testBit i.val → rename (ps i) a.m = a.m)) ∧
    ValidSteps T ps (a.m::pre) t

def tally (S : Fam) (ms : List Mask) := (ms.filter fun m => m ∈ S).length

theorem tally_zero {S : Fam} {ms : List Mask} (z : tally S ms = 0) :
    ∀ x ∈ ms, x ∈ S → False := by
  intro x hx hs
  have e : (ms.filter fun m => m ∈ S) = [] := List.length_eq_zero_iff.mp z
  have q : x ∈ ms.filter (fun m => m ∈ S) := List.mem_filter.mpr ⟨hx,decide_eq_true hs⟩
  rw [e] at q
  contradiction

theorem budget (S : Fam) (ms : List Mask) (n : ms.Nodup) : tally S ms ≤ S.card := by
  unfold tally
  rw [← List.toFinset_card_of_nodup (n.filter _)]
  apply Finset.card_le_card
  intro m hm
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hm)).2

theorem walk_ok (T : Table) (ps : Fin 15 → Label) (S : Fam)
    (pre : List Mask) (xs : List Step) (k swaps u : ℕ)
    (h : Canonical S (pre.reverse ++ xs.map Step.m))
    (v : ValidSteps T ps pre xs)
    (fix : ∀ i, swaps.testBit i → ∃ j : Fin 15, j.val = i ∧ ∀ x ∈ pre, x ∈ S → rename (ps j) x = x)
    (b : tally S (xs.map Step.m) ≤ k)
    (w : walk xs k swaps u) :
    ∃ j, u.testBit j ∧ ∀ m ∈ xs.map Step.m, m ∈ S → (T m).testBit j := by
  induction xs generalizing pre k swaps u with
  | nil =>
    have ne : u ≠ 0 := by simpa [walk] using w
    exact ⟨u.log2,Nat.testBit_log2 ne,by simp⟩
  | cons a xs ih =>
    by_cases z : k = 0
    · have ne : u ≠ 0 := by simpa [walk,z] using w
      exact ⟨u.log2,Nat.testBit_log2 ne,fun m p q => (tally_zero (by omega : tally S _ = 0) m p q).elim⟩
    simp only [walk,beq_iff_eq,z,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at w
    simp only [ValidSteps] at v
    obtain ⟨hc,hn,flags,vt⟩ := v
    have ht : Canonical S ((a.m::pre).reverse ++ xs.map Step.m) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons] using h
    by_cases mem : a.m ∈ S
    · have ok : swaps &&& a.bad = 0 := by
        by_contra e
        have f := Nat.testBit_log2 e
        rw [Nat.testBit_and,Bool.and_eq_true] at f
        obtain ⟨i,he,g⟩ := fix _ f.1
        have earlier := (flags i).1 (by rw [he]; exact f.2)
        exact h.cannot (ps i) (fun x hx => g x (List.mem_reverse.mp hx)) a.m mem
          (List.mem_reverse.mpr earlier) (fun hm => hn (List.mem_reverse.mp hm))
      have move : walk xs (k-1) (swaps &&& a.keep) (u &&& a.col) :=
        w.1.resolve_left (not_not.mpr ok)
      have next : tally S (xs.map Step.m) ≤ k-1 := by
        simp [tally,mem] at b ⊢
        omega
      have rest : ∀ i, (swaps &&& a.keep).testBit i → ∃ j : Fin 15, j.val = i ∧
          ∀ x ∈ a.m::pre, x ∈ S → rename (ps j) x = x := by
        intro i hi
        rw [Nat.testBit_and,Bool.and_eq_true] at hi
        obtain ⟨j,hj,g⟩ := fix i hi.1
        refine ⟨j,hj,fun x hx hs => ?_⟩
        rcases List.mem_cons.mp hx with rfl|hx
        · exact (flags j).2 (by rw [hj]; exact hi.2)
        exact g x hx hs
      obtain ⟨j,hu,hj⟩ := ih _ _ _ _ ht vt rest next move
      rw [Nat.testBit_and,Bool.and_eq_true,hc] at hu
      refine ⟨j,hu.1,fun m hm hs => ?_⟩
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hu.2
      exact hj m hm hs
    · have rest : ∀ i, swaps.testBit i → ∃ j : Fin 15, j.val = i ∧
          ∀ x ∈ a.m::pre, x ∈ S → rename (ps j) x = x := by
        intro i hi
        obtain ⟨j,hj,g⟩ := fix i hi
        exact ⟨j,hj,fun x hx hs => g x ((List.mem_cons.mp hx).resolve_left
          (fun eq => mem (eq ▸ hs))) hs⟩
      have next : tally S (xs.map Step.m) ≤ k := by simpa [tally,mem] using b
      obtain ⟨j,hu,hj⟩ := ih _ _ _ _ ht vt rest next w.2
      exact ⟨j,hu,fun m hm hs => hj m ((List.mem_cons.mp hm).resolve_left
        (fun eq => mem (eq ▸ hs))) hs⟩

#print axioms walk_ok
end Words6

namespace Words6

def flagOK (T : Table) (ps : Fin 15 → Label) (pre : List Mask) (a : Step) : Prop :=
  a.col = T a.m ∧ a.m ∉ pre ∧
    (∀ i : Fin 15, (a.bad.testBit i.val → rename (ps i) a.m ∈ pre) ∧
      (a.keep.testBit i.val → rename (ps i) a.m = a.m))

instance (T : Table) (ps : Fin 15 → Label) (pre : List Mask) (a : Step) :
    Decidable (flagOK T ps pre a) := by unfold flagOK; infer_instance

def flags (T : Table) (ps : Fin 15 → Label) : List Mask → List Step → Bool
  | _, [] => true
  | pre,a::t => decide (flagOK T ps pre a) && flags T ps (a.m::pre) t

theorem flags_ok {T ps pre xs} (h : flags T ps pre xs) : ValidSteps T ps pre xs := by
  induction xs generalizing pre with
  | nil => trivial
  | cons a xs ih =>
    simp only [flags,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,ih h.2⟩

theorem by_walk (T : Table) (ps : Fin 15 → Label) (xs : List Step) (U : ℕ)
    (table : Sound T) (f : flags T ps [] xs)
    (n : (xs.map Step.m).Nodup)
    (outside : ∀ m : Mask, m ∉ xs.map Step.m → T m = U)
    (w : walk xs 7 (2^15-1) U) :
    ∀ S : Fam, S.card ≤ 7 → Real (· ∈ S) := by
  apply canonical_suffices (xs.map Step.m)
  intro S hs hc
  have h0 : ∀ i : ℕ, (2^15-1 : ℕ).testBit i → ∃ j : Fin 15, j.val = i ∧
      ∀ x ∈ ([] : List Mask), x ∈ S → rename (ps j) x = x := by
    intro i h
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
    exact ⟨⟨i,h⟩,rfl,by simp⟩
  obtain ⟨j,hj,g⟩ := walk_ok T ps S [] xs 7 _ _ hc (flags_ok f) h0
    ((budget S _ n).trans hs) w
  apply (table j).sub
  intro m hm
  by_cases e : m ∈ xs.map Step.m
  · exact g m e hm
  rw [outside m e]
  exact hj

#print axioms by_walk
end Words6

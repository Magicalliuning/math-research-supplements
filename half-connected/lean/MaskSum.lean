import TableCertificate

/-!
Checking every rooted recurrence with natural-number labels.
The indexing map need not be injective. No unchecked conversion of masks
into finite sets is used in the proof.
-/

open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Masks

variable {n : ℕ} {S T : Finset (Fin n)} {a r : Fin n}

def code (w : Fin n → ℕ) (U : Finset (Fin n)) : ℕ := ∑ i ∈ U, w i

def sumAll (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], z => f z
  | b :: l, z => sumAll f l z + sumAll f l (z+b)

def visit (p : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], u => p u
  | b :: l, u => visit p l u && visit p l (b :: u)

def row (root : ℕ) (e f : ℕ → ℕ) (u : List ℕ) : Bool :=
  let z := root + u.sum
  sumAll (fun t => f t * 2 ^ e (z-t)) u root == 2 ^ e z

private lemma no_mem (ha : a ∉ S) (ht : T ∈ S.powerset) : a ∉ T :=
  fun h => ha (mem_powerset.mp ht h)

private lemma inject (ha : a ∉ S) :
    Set.InjOn (insert a) (↑S.powerset : Set (Finset (Fin n))) := by
  intro U hu V hv h
  have hh := congrArg (fun t : Finset (Fin n) => t.erase a) h
  simpa only [Finset.erase_insert (no_mem ha hu), Finset.erase_insert (no_mem ha hv)] using hh

private lemma step (ha : a ∉ S) (F : Finset (Fin n) → ℕ) :
    (∑ T ∈ (insert a S).powerset, F T) =
    (∑ T ∈ S.powerset, F T) + ∑ T ∈ S.powerset, F (insert a T) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T ht hi
    obtain ⟨U, _, rfl⟩ := mem_image.mp hi
    exact no_mem ha ht (mem_insert_self _ _)
  rw [powerset_insert, sum_union hd, sum_image (inject ha)]

theorem sumAll_spec (w : Fin n → ℕ) (f : ℕ → ℕ) (l : List (Fin n))
    (hl : l.Nodup) (z : ℕ) :
    sumAll f (l.map w) z = ∑ T ∈ l.toFinset.powerset, f (z + code w T) := by
  induction l generalizing z with
  | nil => simp [sumAll, code]
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    have h : a ∉ l.toFinset := mt List.mem_toFinset.mp ha
    rw [List.map_cons, sumAll, List.toFinset_cons, step h, ih hn, ih hn]
    apply congrArg ((∑ T ∈ l.toFinset.powerset, f (z + code w T)) + ·)
    refine Finset.sum_congr rfl ?_
    intro T ht
    simp only [code, sum_insert (no_mem h ht), Nat.add_assoc]

theorem visit_spec (w : Fin n → ℕ) (p : List ℕ → Bool) (l : List (Fin n))
    (acc : List ℕ) (h : visit p (l.map w) acc = true) (hs : S ⊆ l.toFinset) :
    ∃ u : List (Fin n), u.Nodup ∧ u.toFinset = S ∧ p (u.map w ++ acc) = true := by
  induction l generalizing S acc with
  | nil =>
    have he : S = ∅ := Finset.Subset.antisymm (by simpa only [List.toFinset_nil] using hs)
      (Finset.empty_subset _)
    exact ⟨[], List.nodup_nil, he.symm, h⟩
  | cons a l ih =>
    rw [List.map_cons, visit, Bool.and_eq_true] at h
    rw [List.toFinset_cons] at hs
    by_cases ha : a ∈ S
    · have ht : S.erase a ⊆ l.toFinset := by
        intro b hb
        obtain ⟨hne, hm⟩ := mem_erase.mp hb
        exact (mem_insert.mp (hs hm)).resolve_left hne
      obtain ⟨u, hu, he, hp⟩ := ih _ h.2 ht
      have hn : a ∉ u := by
        intro hm
        exact Finset.notMem_erase a S (he ▸ List.mem_toFinset.mpr hm)
      refine ⟨u ++ [a], ?_, ?_, ?_⟩
      · simp [List.nodup_append, hu]
        intro b hb heq
        exact hn (heq ▸ hb)
      · simp [he, Finset.insert_erase ha]
      · simpa using hp
    · have ht : S ⊆ l.toFinset := by
        intro b hb
        rcases mem_insert.mp (hs hb) with he | hm
        · exact False.elim (ha (he ▸ hb))
        · exact hm
      exact ih _ h.1 ht

lemma code_sub (w : Fin n → ℕ) (ht : T ⊆ S) :
    code w S - code w T = code w (S \ T) := by
  unfold code
  exact Nat.sub_eq_of_eq_add (sum_sdiff ht).symm

lemma code_insert (w : Fin n → ℕ) (ha : a ∉ S) :
    code w (insert a S) = w a + code w S := by
  exact sum_insert ha

private lemma subs_insert (ha : a ∉ S) :
    subs (insert a S) a = S.powerset.image (insert a) := by
  ext U
  simp only [subs, mem_filter, powerset_insert, mem_union]
  constructor
  · rintro ⟨h | h, hm⟩
    · exact False.elim (no_mem ha h hm)
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨_, _, rfl⟩ := mem_image.mp h
    exact mem_insert_self _ _

theorem row_spec (w : Fin n → ℕ) (e f : ℕ → ℕ) (u : List (Fin n))
    (hu : u.Nodup) (hn : r ∉ u.toFinset) (h : row (w r) e f (u.map w) = true) :
    let U := insert r u.toFinset
    2 ^ e (code w U) =
      ∑ T ∈ subs U r, f (code w T) * 2 ^ e (code w (U \ T)) := by
  unfold row at h
  dsimp only at h ⊢
  have hz : w r + (u.map w).sum = code w (insert r u.toFinset) := by
    rw [code_insert w hn]
    exact congrArg (w r + ·) (List.sum_toFinset w hu).symm
  rw [beq_iff_eq, hz, sumAll_spec w _ _ hu] at h
  rw [← h, subs_insert hn, sum_image (inject hn)]
  refine Finset.sum_congr rfl ?_
  intro T ht
  have hi : insert r T ⊆ insert r u.toFinset :=
    Finset.insert_subset_insert r (mem_powerset.mp ht)
  rw [← code_insert w (no_mem hn ht), code_sub w hi]

theorem check_of_rows (w : Fin n → ℕ) (e f : ℕ → ℕ) (h0 : e 0 = 0)
    (h : ∀ S : Finset (Fin n), r ∈ S → 2 ^ e (code w S) =
      ∑ T ∈ subs S r, f (code w T) * 2 ^ e (code w (S \ T))) :
    check r (fun S => e (code w S)) (fun S => f (code w S)) := by
  intro S hs
  have hr : r ∈ S := (mem_filter.mp hs).2
  have hm : S ∈ subs S r := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hr⟩
  have hc := h S hr
  rw [← Finset.add_sum_erase _ _ hm, show S \ S = ∅ by ext; simp,
    show code w ∅ = 0 by simp [code], h0, pow_zero, mul_one] at hc
  exact (Nat.sub_eq_of_eq_add hc).symm

#print axioms sumAll_spec
#print axioms visit_spec
#print axioms row_spec
#print axioms check_of_rows

end OMA.S_half_connected_spanning_subgraphs.RootDP.Masks

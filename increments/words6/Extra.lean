import Coverage
import Transfer

namespace Words6

/-- Neighbourhoods of size at most one or exactly six. -/
def FreeMask (m : Mask) : Prop :=
  (∀ i, bit m i = true) ∨ (∀ i j, bit m i = true → bit m j = true → i = j)

theorem free_outside : ∀ m, FreeMask m → m ∉ pool.map Step.m := by
  unfold FreeMask
  decide +kernel

theorem free_move (p : Label) {m : Mask} (h : FreeMask m) : FreeMask (rename p m) := by
  unfold FreeMask
  simp only [bit_rename]
  rcases h with a|a
  · exact .inl (fun _ => a _)
  exact .inr (fun i j hi hj => p.injective (a _ _ hi hj))

theorem all_extra (S : Fam) (size : S.card ≤ 7) : Real (fun m => m ∈ S ∨ FreeMask m) := by
  classical
  by_contra h
  let l := pool.map Step.m
  let bad := Finset.univ.filter (fun T : Fam =>
    T.card ≤ 7 ∧ ¬ Real (fun m => m ∈ T ∨ FreeMask m))
  have mem : ∀ T, T ∈ bad ↔ T.card ≤ 7 ∧ ¬ Real (fun m => m ∈ T ∨ FreeMask m) := by
    intro T; simp [bad]
  obtain ⟨T,hT,top⟩ := Finset.exists_max_image bad (fun U => grade U l)
    ⟨S,(mem S).mpr ⟨size,h⟩⟩
  obtain ⟨b,fail⟩ := (mem T).mp hT
  have c : Canonical T l := by
    intro p
    apply top
    apply (mem _).mpr
    refine ⟨le_trans Finset.card_image_le b,fun e => fail (e.relabel p ?_)⟩
    rintro m (hm|hm)
    · exact .inl (Finset.mem_image_of_mem _ hm)
    exact .inr (free_move p hm)
  have init : ∀ i, (32767:ℕ).testBit i → ∃ j : Fin 15, j.val = i ∧
      ∀ x ∈ ([] : List Mask), x ∈ T → rename (trans j) x = x := by
    intro i hi
    change (2^15-1:ℕ).testBit i = true at hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
    exact ⟨⟨i,hi⟩,rfl,by simp⟩
  obtain ⟨j,hj,g⟩ := walk_ok tab5 trans T [] pool 7 32767 full c (flags_ok checked)
    init ((budget T _ distinct).trans b) node461
  apply fail
  apply (table_sound j).sub
  intro m hm
  by_cases e : m ∈ l
  · exact g m e (hm.resolve_right (fun a => free_outside m a e))
  rw [rest _ e]
  exact hj

/-- Arbitrary finite right side, with no bound on the number of twins,
isolates, leaves or full neighbourhoods. -/
theorem enough_seven_masks {n : ℕ} (E : Fin 6 → Fin n → Prop)
    (T : Fam) (size : T.card ≤ 7)
    (covered : ∀ r, ∃ m, (m ∈ T ∨ FreeMask m) ∧ ∀ i, E i r ↔ incidence i m) :
    Rep E 3 := by
  choose f g e using covered
  let s : Fin n → {m // m ∈ T ∨ FreeMask m} := fun r => ⟨f r,g r⟩
  have H : Rep (fun i (m : {m // m ∈ T ∨ FreeMask m}) => incidence i m.val) 3 :=
    all_extra T size
  have rep := H.blowup (by decide) id Function.injective_id s
  have eq : (fun i r => incidence (id i) (s r).val) = E := by
    funext i r
    exact propext (e r i).symm
  rw [eq] at rep
  exact rep

#print axioms enough_seven_masks
end Words6

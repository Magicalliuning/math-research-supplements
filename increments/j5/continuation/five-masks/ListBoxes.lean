import ListSigns
import ListSlice

/-! A small selection of five-gap tests for a fixed list. The signs
are computed before selecting the masks. Different masks may use
different two-triple certificates. -/
noncomputable section
namespace Qutrit.CommonList

abbrev Site := Fin 8
abbrev FaceSet := Finset Site

def allowA (a : Bool) : FaceSet := if a then {6} else {0,7}
def allowB (b : Bool) : FaceSet := if b then {1,3} else {2,4}

def options (i j : Site) : FaceSet :=
  ((Finset.univ.erase i).erase j).erase 5

def faceAt (i j k : Site) : FaceSet :=
  ((Finset.univ.erase i).erase j).erase k

def boxes (a b : Bool) : Finset FaceSet :=
  (allowA a).biUnion fun i => (allowB b).biUnion fun j =>
    (options i j).image fun k => faceAt i j k

def signA (b : Fees) : Bool := decide (b 6 ≤ b 0 + b 7)
def signB (b : Fees) : Bool := decide (b 1 + b 3 ≤ b 2 + b 4)
def selected (b : Fees) := boxes (signA b) (signB b)

set_option maxHeartbeats 1200000 in
theorem box_counts (a b : Bool) : (boxes a b).card = if a then 9 else 16 := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 1200000 in
theorem box_shape (a b : Bool) : ∀ S ∈ boxes a b, S.card = 5 ∧ 5 ∈ S := by
  intro T ht
  obtain ⟨i,hi,h'⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp h'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
  have hdis : j ≠ i ∧ i ≠ 5 ∧ j ≠ 5 := by
    have hh : ∀ a b : Bool, ∀ i j : Site, i ∈ allowA a → j ∈ allowB b →
        j ≠ i ∧ i ≠ 5 ∧ j ≠ 5 := by decide +kernel
    exact hh a b i j hi hj
  simp only [options,Finset.mem_erase,Finset.mem_univ,and_true] at hk
  have hi' : i ∈ (Finset.univ : FaceSet) := Finset.mem_univ _
  have hj' : j ∈ (Finset.univ.erase i : FaceSet) := by simp [hdis.1]
  have hk' : k ∈ ((Finset.univ.erase i).erase j : FaceSet) := by simp [hk.2.1,hk.2.2]
  refine ⟨?_,?_⟩
  · rw [faceAt,Finset.card_erase_of_mem hk',Finset.card_erase_of_mem hj',
      Finset.card_erase_of_mem hi',Finset.card_univ,Fintype.card_fin]
  · simp only [faceAt,Finset.mem_erase]
    exact ⟨Ne.symm hk.1,Ne.symm hdis.2.2,Ne.symm hdis.2.1,Finset.mem_univ _⟩

theorem selected_count (b : Fees) :
    (selected b).card = if b 6 ≤ b 0+b 7 then 9 else 16 := by
  rw [selected,box_counts]
  simp [signA]

theorem memA (b : Fees) (i : Site) : i ∈ allowA (signA b) ↔ chooseA b i := by
  unfold chooseA
  split <;> rename_i h <;> simp [signA,allowA,h]

theorem memB (b : Fees) (j : Site) : j ∈ allowB (signB b) ↔ chooseB b j := by
  unfold chooseB
  split <;> rename_i h <;> simp [signB,allowB,h]

theorem mem_option (i j k : Site) :
    k ∈ options i j ↔ k ≠ 5 ∧ k ≠ j ∧ k ≠ i := by simp [options]

theorem mem_face (i j k n : Site) :
    n ∈ faceAt i j k ↔ n ≠ k ∧ n ≠ j ∧ n ≠ i := by simp [faceAt]

theorem omitted_option (i j : Site) {T : FaceSet} (ht : smallMask T) :
    ∃ k ∈ options i j, k ∉ T := by
  have h5 : (insert (5 : Site) T).card ≤ 5 := by
    rcases ht with h|⟨h,h'⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · rwa [Finset.insert_eq_of_mem h]
  let U := insert i (insert j (insert (5 : Site) T))
  have hU : U.card ≤ 7 := by
    unfold U
    have h₀ := Finset.card_insert_le j (insert (5 : Site) T)
    have h₁ := Finset.card_insert_le i (insert j (insert (5 : Site) T))
    omega
  have he : ∃ k, k ∉ U := by
    by_contra! h
    have hfull : U = Finset.univ := Finset.eq_univ_of_forall h
    rw [hfull,Finset.card_univ,Fintype.card_fin] at hU
    omega
  obtain ⟨k,hk⟩ := he
  simp only [U,Finset.mem_insert,not_or] at hk
  exact ⟨k,(mem_option _ _ _).mpr ⟨hk.2.2.1,hk.2.1,hk.1⟩,hk.2.2.2⟩

theorem selected_iff (b : Fees) :
    Valid b ↔ ∀ T ∈ selected b, ValidOn (↑T) b := by
  constructor
  · exact fun h _ _ x hx _ => h x hx
  intro h
  apply (sign_iff _).mpr
  intro i j hi hj
  apply (sparse_iff _ _).mpr
  intro T hT ht
  obtain ⟨k,hk,hn⟩ := omitted_option i j ht
  have he : faceAt i j k ∈ selected b := Finset.mem_biUnion.mpr
    ⟨i,(memA b _).mpr hi,Finset.mem_biUnion.mpr ⟨j,(memB b _).mpr hj,
      Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩⟩
  have hsub : T ⊆ faceAt i j k := by
    intro n ht'
    have hg : n ≠ i ∧ n ≠ j := hT ht'
    exact (mem_face ..).mpr ⟨fun e => hn (e ▸ ht'),hg.2,hg.1⟩
  exact fun x hx hg => h _ he x hx (fun n hn' => hg n (fun h' => hn' (hsub h')))

theorem selected_slice (b : Fees) :
    Valid b ↔ ∀ T ∈ selected b, ∃ v w, Sector v w ∧ w ≤ v^2 ∧ Slice (↑T) b v w := by
  simp_rw [selected_iff b,two_variable]

#print axioms box_counts
#print axioms box_shape
#print axioms selected_count
#print axioms omitted_option
#print axioms selected_iff
#print axioms selected_slice
end Qutrit.CommonList

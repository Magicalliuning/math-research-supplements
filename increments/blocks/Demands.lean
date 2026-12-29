import Response

/-!
Encoding prescribed sums above and below the central value 2D+1.
Liuning Peng with OpenAI Codex, following the two lists of displacements
in the construction of Chen, Fu, Wang and Zhou.
-/

open Finset
namespace PrescribedSums
abbrev Bag := Multiset ℕ

def listBag {a : ℕ} (f : Fin a → ℕ) : Bag := ∑ i, ({f i} : Bag)

lemma list_mem {a : ℕ} {f : Fin a → ℕ} {v : ℕ} :
    v ∈ listBag f ↔ ∃ i, f i = v := by simp [listBag,Multiset.mem_sum,eq_comm]

lemma list_size {a : ℕ} (f : Fin a → ℕ) : (listBag f).card = a := by
  simp [listBag,Multiset.card_sum]

lemma list_sorted (A : Bag) : ∃ a, ∃ f : Fin a → ℕ, Monotone f ∧ listBag f = A := by
  let l := A.sort (· ≤ ·)
  have e : (l : Bag) = A := Multiset.sort_eq A (· ≤ ·)
  refine ⟨l.length,l.get,?_,?_⟩
  · intro i j ij
    rcases ij.eq_or_lt with eq|lt
    · subst j; exact le_rfl
    exact List.pairwise_iff_get.mp (Multiset.pairwise_sort A (· ≤ ·)) i j lt
  · have h := Multiset.sum_map_singleton (l : Bag)
    rw [Multiset.map_coe,Multiset.sum_coe,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn] at h
    simpa [listBag,List.ofFn_get,e,Function.comp_def] using h

lemma list_map {a : ℕ} (f : Fin a → ℕ) (g : ℕ → ℕ) :
    listBag (fun i => g (f i)) = (listBag f).map g := by
  change _ = (Multiset.mapAddMonoidHom g) (listBag f)
  unfold listBag
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (Multiset.map_singleton _ _).symm

def demands (D : ℕ) (d : Demands) : Bag :=
  listBag (fun i => 2*D+1+d.u i) + listBag (fun j => 2*D+1-d.v j)

theorem represent (D : ℕ) (A : Bag) : ∃ d : Demands, demands D d = A := by
  let hi := A.filter (fun v => 2*D+1 ≤ v)
  let lo := A.filter (fun v => ¬2*D+1 ≤ v)
  obtain ⟨a,u,hu,eu⟩ := list_sorted (hi.map (fun v => v-(2*D+1)))
  obtain ⟨b,v,hv,ev⟩ := list_sorted (lo.map (fun v => 2*D+1-v))
  have pos (i) : 1 ≤ v i := by
    have m : v i ∈ listBag v := list_mem.mpr ⟨i,rfl⟩
    rw [ev] at m
    obtain ⟨w,hw,e⟩ := Multiset.mem_map.mp m
    have := (Multiset.mem_filter.mp hw).2
    omega
  have le : listBag (fun i => 2*D+1+u i) = hi := by
    rw [list_map u (fun w => 2*D+1+w),eu,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id hi]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  have re : listBag (fun i => 2*D+1-v i) = lo := by
    rw [list_map v (fun w => 2*D+1-w),ev,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id lo]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  refine ⟨⟨a,b,u,v,hu,hv,pos⟩,?_⟩
  change listBag (fun i => 2*D+1+u i) + listBag (fun i => 2*D+1-v i) = A
  rw [le,re]
  exact Multiset.filter_add_not _ _

def ge (A : Bag) (k : ℕ) := (A.filter (fun v => k ≤ v)).card

lemma ge_add (A B : Bag) (k) : ge (A+B) k = ge A k + ge B k := by
  simp [ge,Multiset.filter_add]

lemma ge_list {a} (f : Fin a → ℕ) (k) : ge (listBag f) k = tailCount f k := by
  let F : Bag →+ ℕ := { toFun := fun A => ge A k, map_zero' := by simp [ge],
                         map_add' := fun A B => ge_add A B k }
  have one (v : ℕ) : F {v} = if k ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => k ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (listBag f) = _
  rw [listBag,map_sum,tailCount,card_filter]
  exact sum_congr rfl fun i _ => one (f i)

lemma demanded_count (D : ℕ) (d : Demands) : (demands D d).card = d.a+d.b := by
  rw [demands,Multiset.card_add,list_size,list_size]

lemma ge_up (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) :
    ge (demands D d) (2*D+1+k) = tailCount d.u k := by
  rw [demands,ge_add,ge_list,ge_list]
  have zero : (univ.filter fun i => 2*D+1+k ≤ 2*D+1-d.v i) = ∅ := by ext; simp; omega
  simp only [tailCount,zero,card_empty,add_zero,Nat.add_le_add_iff_left]

lemma ge_down (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 2*D+1) :
    ge (demands D d) (2*D+2-k) + tailCount d.v k = d.a+d.b := by
  rw [demands,ge_add,ge_list,ge_list]
  have all : (univ.filter fun i => 2*D+2-k ≤ 2*D+1+d.u i) = univ := by ext; simp; omega
  have low : (univ.filter fun i => 2*D+2-k ≤ 2*D+1-d.v i) =
      (univ.filter fun i => ¬k ≤ d.v i) := by ext; simp; omega
  unfold tailCount
  rw [all,card_univ,Fintype.card_fin,low,add_assoc,add_comm (filter _ _).card,
      card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

lemma lower {D k : ℕ} {d : Demands} (h : ∀ v ∈ demands D d, D+k < v) (j) :
    d.v j + k ≤ D := by
  have := h _ (Multiset.mem_add.mpr (Or.inr (list_mem.mpr ⟨j,rfl⟩)) :
    2*D+1-d.v j ∈ demands D d)
  omega

lemma compare_raw {D k : ℕ} {d e : Demands} (pos : ∀ v ∈ demands D e, D+k < v)
    (h : ∀ w, ge (demands D d) w ≤ ge (demands D e) w) : Dominates e d := by
  have size : d.a+d.b ≤ e.a+e.b := by
    rw [← demanded_count D d,← demanded_count D e]
    simpa [ge] using h 0
  refine ⟨size,?_,?_⟩
  · intro j hj
    rw [← ge_up D d hj,← ge_up D e hj]
    exact h _
  · intro j hj
    by_cases js : j ≤ 2*D+1
    · have := ge_down D d hj js
      have := ge_down D e hj js
      have := h (2*D+2-j)
      omega
    · have z : (univ.filter fun i => j ≤ e.v i) = ∅ := by
        ext i
        have := lower pos i
        simp; omega
      rw [tailCount,z,card_empty]
      omega
end PrescribedSums

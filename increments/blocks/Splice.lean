import Fixed

/-!
Eliminating virtual labels from an exact partition.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset
abbrev Bins := Multiset Bag

def Proper (B : Bag) := 2 ≤ B.card ∧ ∀ i ∈ B, 1 ≤ i
def Realizes (A X : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum = X ∧ ∀ B ∈ P, Proper B

lemma whole_mem {v : ℕ} {P : Bins} (h : v ∈ P.sum) : ∃ B ∈ P, v ∈ B := by
  induction P using Multiset.induction_on with
  | empty => simp at h
  | cons B P ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨B,by simp,h⟩
    · obtain ⟨C,hc,e⟩ := ih h
      exact ⟨C,by simp [hc],e⟩

lemma Proper.avoid {B : Bag} (h : Proper B) : B.sum ∉ B := by
  have weight (T : Bag) (hp : ∀ i ∈ T, 1 ≤ i) : T.card ≤ T.sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih =>
      have := hp v (by simp)
      have := ih (fun i hi => hp i (by simp [hi]))
      rw [Multiset.sum_cons,Multiset.card_cons]
      omega
  intro bad
  obtain ⟨T,eq⟩ := Multiset.exists_cons_of_mem bad
  have e := congrArg Multiset.sum eq
  rw [Multiset.sum_cons] at e
  have size := h.1
  rw [eq,Multiset.card_cons] at size
  have := weight T (fun i hi => h.2 i (by rw [eq]; simp [hi]))
  omega

theorem cancel_one {v : ℕ} {A X : Bag}
    (sol : Realizes ({v}+A) ({v}+X)) : Realizes A X := by
  obtain ⟨P,assign,total,good⟩ := sol
  have m : v ∈ P.map Multiset.sum := by rw [assign]; simp
  obtain ⟨B,bm,w⟩ := Multiset.mem_map.mp m
  have pb := good B bm
  obtain ⟨Q,e⟩ := Multiset.exists_cons_of_mem bm
  have vq : v ∈ Q.sum := by
    have h : v ∈ P.sum := by rw [total]; simp
    rw [e,Multiset.sum_cons,Multiset.mem_add] at h
    exact h.resolve_left (fun bad => pb.avoid (by rwa [w]))
  obtain ⟨C,cm,vc⟩ := whole_mem vq
  have pc := good C (by rw [e]; simp [cm])
  obtain ⟨R,d⟩ := Multiset.exists_cons_of_mem cm
  obtain ⟨U,f⟩ := Multiset.exists_cons_of_mem vc
  refine ⟨(B+U) ::ₘ R,?_,?_,?_⟩
  · rw [e,d,Multiset.map_cons,Multiset.map_cons,w,Multiset.singleton_add] at assign
    have eq : C.sum ::ₘ (R.map Multiset.sum) = A := by
      apply add_left_cancel (a:=({v} : Bag))
      simpa only [Multiset.singleton_add] using assign
    rw [Multiset.map_cons,Multiset.sum_add,w]
    rw [f,Multiset.sum_cons] at eq
    exact eq
  · rw [e,d,Multiset.sum_cons,Multiset.sum_cons,f,← Multiset.singleton_add] at total
    rw [Multiset.sum_cons]
    apply add_left_cancel (a:=({v} : Bag))
    exact Eq.trans (by ac_rfl) total
  · intro W hw
    rcases Multiset.mem_cons.mp hw with rfl|wr
    · refine ⟨by rw [Multiset.card_add]; have := pb.1; omega,?_⟩
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact pb.2 i hi
      · exact pc.2 i (by rw [f]; simp [hi])
    · exact good W (by rw [e,d]; simp [wr])

theorem cancel_common {A X : Bag} (V : Bag)
    (sol : Realizes (A+V) (X+V)) : Realizes A X := by
  induction V using Multiset.induction_on with
  | empty => simpa using sol
  | cons v V ih =>
    rw [← Multiset.singleton_add,← add_assoc,← add_assoc,
        add_comm A ({v} : Bag),add_comm X ({v} : Bag),add_assoc,add_assoc] at sol
    exact ih (cancel_one sol)

lemma realize_pairs {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    Realizes (∑ i, ({a i + b i} : Bag)) ((∑ i, ({a i} : Bag)) + ∑ i, ({b i} : Bag)) := by
  let f (i : ι) : Bag := {a i}+{b i}
  refine ⟨∑ i, ({f i} : Bins),?_,?_,?_⟩
  · change Multiset.mapAddMonoidHom Multiset.sum (∑ i, ({f i} : Bins)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change (({f i} : Bins).map Multiset.sum) = _
    simp [f]
  · rw [Multiset.sum_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Multiset.sum_singleton _
  · intro B hb
    obtain ⟨i,_,he⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp he]
    simp [Proper,f]
    exact ⟨pa i,pb i⟩

end PrescribedSums

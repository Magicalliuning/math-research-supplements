import Recovery
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Reversible substitution for sum and size labels.
Liuning Peng with OpenAI Codex. Motivated by the injective recovery check
of the finite-input protocol in OpenAI math, group 387, and by the
elimination of virtual labels in prescribed-sum constructions.
-/
namespace BlockNetwork
abbrev Label := ℕ × ℕ
abbrev Packet := Multiset Label
abbrev Forest := Multiset Packet

def positive (B : Packet) := ∀ v ∈ B, 0 < v.1
def proper (B : Packet) := 2 ≤ B.card ∧ positive B
def binary (B : Packet) := B.card = 2 ∧ positive B

def realizes (P : Packet → Prop) (roots stock : Packet) : Prop :=
  ∃ R : Forest, R.map Multiset.sum = roots ∧ R.sum = stock ∧ ∀ B ∈ R, P B

def Network (roots stock : Packet) : Prop :=
  ∃ V : Packet, realizes binary (roots+V) (stock+V)

lemma rank (B : Packet) (h : positive B) : B.card ≤ B.sum.1 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have := ih (fun v hv => h v (by simp [hv]))
    have := h i (by simp)
    simp only [Multiset.card_cons,Multiset.sum_cons,Prod.fst_add]
    omega

lemma earlier {B : Packet} (h : proper B) {v} (hv : v ∈ B) : v.1 < B.sum.1 := by
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hv
  have size := h.1
  have r := rank R (fun i hi => h.2 i (by rw [e]; simp [hi]))
  rw [e,Multiset.card_cons] at size
  rw [e,Multiset.sum_cons,Prod.fst_add]; omega

lemma decode_merge (B C : Packet) : B+C-B = C := by simp

lemma merged_profile {B : Packet} {v : Label} (h : B.sum = v) (C : Packet) :
    (B+C).sum = (v ::ₘ C).sum := by rw [Multiset.sum_add,h,Multiset.sum_cons]

lemma whole_mem {v : Label} {P : Forest} (h : v ∈ P.sum) : ∃ B ∈ P, v ∈ B := by
  induction P using Multiset.induction_on with
  | empty => simp at h
  | cons B P ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨B,by simp,h⟩
    · obtain ⟨C,hc,e⟩ := ih h
      exact ⟨C,by simp [hc],e⟩

/-- A log consists of the expanded child and the merged node. Both
original nodes can be recovered. The other nodes are unchanged. -/
def undo (B D : Packet) (R : Forest) : Forest :=
  B ::ₘ (B.sum ::ₘ (D-B)) ::ₘ R

lemma splice {v : Label} {A X : Packet} {P : Forest}
    (assign : P.map Multiset.sum = {v}+A) (total : P.sum = {v}+X)
    (good : ∀ B ∈ P, proper B) :
    ∃ B D R, B.sum = v ∧ P = undo B D R ∧
      (∀ w ∈ B, w.1 < v.1) ∧ v.1 < D.sum.1 ∧
      (D ::ₘ R).map Multiset.sum = A ∧ (D ::ₘ R).sum = X ∧
      ∀ Z ∈ D ::ₘ R, proper Z := by
  have m : v ∈ P.map Multiset.sum := by rw [assign]; simp
  obtain ⟨B,bm,w⟩ := Multiset.mem_map.mp m
  have pb := good B bm
  obtain ⟨Q,e⟩ := Multiset.exists_cons_of_mem bm
  have vq : v ∈ Q.sum := by
    have h : v ∈ P.sum := by rw [total]; simp
    rw [e,Multiset.sum_cons,Multiset.mem_add] at h
    exact h.resolve_left (fun bad => by have := earlier pb bad; rw [w] at this; omega)
  obtain ⟨C,cm,vc⟩ := whole_mem vq
  have pc := good C (by rw [e]; simp [cm])
  obtain ⟨R,d⟩ := Multiset.exists_cons_of_mem cm
  obtain ⟨U,f⟩ := Multiset.exists_cons_of_mem vc
  have ed : (B+U).sum = C.sum := by rw [f]; exact merged_profile w U
  refine ⟨B,B+U,R,w,?_,?_,?_,?_,?_,?_⟩
  · rw [e,d,f,undo,w,decode_merge]
  · intro z hz; rw [← w]; exact earlier pb hz
  · rw [ed]; exact earlier pc vc
  · rw [e,d,Multiset.map_cons,Multiset.map_cons,w] at assign
    rw [Multiset.map_cons,ed]
    apply add_left_cancel (a:=({v} : Packet))
    simpa only [Multiset.singleton_add] using assign
  · rw [e,d,Multiset.sum_cons,Multiset.sum_cons,f,← Multiset.singleton_add] at total
    rw [Multiset.sum_cons]
    apply add_left_cancel (a:=({v} : Packet))
    exact Eq.trans (by ac_rfl) total
  · intro W hw
    rcases Multiset.mem_cons.mp hw with rfl|wr
    · refine ⟨by rw [Multiset.card_add]; have := pb.1; omega,?_⟩
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact pb.2 i hi
      · exact pc.2 i (by rw [f]; simp [hi])
    · exact good W (by rw [e,d]; simp [wr])

theorem cancel {A X : Packet} (V : Packet)
    (sol : realizes proper (A+V) (X+V)) : realizes proper A X := by
  induction V using Multiset.induction_on with
  | empty => simpa using sol
  | cons v V ih =>
    rw [← Multiset.singleton_add,← add_assoc,← add_assoc,
        add_comm A ({v} : Packet),add_comm X ({v} : Packet),add_assoc,add_assoc] at sol
    obtain ⟨P,assign,total,good⟩ := sol
    obtain ⟨B,D,R,_,_,_,_,ea,ex,eh⟩ := splice assign total good
    exact ih ⟨D ::ₘ R,ea,ex,eh⟩
end BlockNetwork

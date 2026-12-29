import Wires
namespace ForestWords
open Four
variable {V : Type} {b : ℕ}

lemma wireSplit (l t : List (Edge V)) (h : t.length ≤ b) :
    wire b l t = wire b [] t ++ liftL b l := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.length_cons] at h
    have hn : t.length < b := by omega
    rw [wire,wire,dif_pos hn,dif_pos hn,ih (by omega)]
    simp only [bundle,List.append_assoc]

lemma wireCleanWith (w l t : List (Edge V)) (h : t.length ≤ b)
    (hw : clean (w ++ l)) (pr : proper t) :
    clean (liftL b w ++ wire b l t) := by
  have hc := wireClean hw pr h
  rw [wireSplit _ _ h] at hc ⊢
  have e : liftL b (w ++ l) = liftL b w ++ liftL b l := List.map_append
  rw [e,← List.append_assoc] at hc
  rw [← List.append_assoc]
  exact cleanPerm (List.Perm.append_right _ List.perm_append_comm) hc

lemma wireSignature (p : Port → V) (l t : List (Edge V)) (pr : proper t)
    (ht : t.length ≤ b) :
    signature (liftV ∘ p) (wire b l t) =
      fun j => (27 : ℤ)^t.length * signature p (t ++ l) j := by
  funext j
  have eq : (trial j).map (send ((liftV (b := b)) ∘ p)) =
      liftL b ((trial j).map (send p)) := by unfold liftL; rw [List.map_map]; rfl
  unfold signature vec
  simp only [List.nil_append,eq,wireScore _ _ _ pr ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem wireDefect (p : Port → V) (l t : List (Edge V)) (pr : proper t)
    (ht : t.length ≤ b) :
    defect (signature (liftV ∘ p) (wire b l t)) =
      ((27 : ℤ)^t.length)^2 * defect (signature p (t ++ l)) := by
  rw [wireSignature p l t pr ht]
  unfold defect
  ring

namespace Four

def req (i j : Contact) (m n : ℕ) : Probe :=
  List.replicate m (point i) ++ List.replicate n (point j)

inductive Test : Probe → Prop
  | xw (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) : Test (req 1 4 m n)
  | yz (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) : Test (req 2 3 m n)
  | xy : Test (req 2 1 1 1)
  | xz : Test (req 3 1 1 1)

lemma fit {t : Probe} (h : Test t) : t.length ≤ 4 := by
  cases h <;> simp only [req,List.length_append,List.length_replicate] <;> omega

lemma reqProper {p : Port → V} (inj : Function.Injective p) (i j : Contact)
    (m n : ℕ) : proper ((req i j m n).map (send p)) := by
  have ne : ∀ k : Contact, (point k).1 ≠ (point k).2 := by decide +kernel
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp ha with h|h
  · obtain rfl := (List.mem_replicate.mp h).2
    exact fun q => ne i (inj q)
  · obtain rfl := (List.mem_replicate.mp h).2
    exact fun q => ne j (inj q)

def marks (p : Port → V) := [(p 0,p 1),(p 2,p 3)]
def graphTest (p : Port → V) (l : List (Edge V)) (t : Probe) :=
  wire 4 l (t.map (send p))

theorem simpleTest {p : Port → V} (inj : Function.Injective p) (l : List (Edge V))
    (h : clean (marks p ++ l)) {t : Probe} (ht : Test t) :
    clean (marks (liftV ∘ p) ++ graphTest p l t) := by
  have pr : proper (t.map (send p)) := by cases ht <;> apply reqProper inj
  have size : (t.map (send p)).length ≤ 4 := by simpa using fit ht
  exact wireCleanWith (marks p) l _ size h pr

noncomputable def readTest (p : Port → V) (l : List (Edge V)) (t : Probe) :=
  defect (signature (liftV ∘ p) (graphTest p l t))

lemma reqFormula {p : Port → V} (inj : Function.Injective p) (l : List (Edge V))
    {i j : Contact} {m n : ℕ} (ht : Test (req i j m n)) :
    readTest p l (req i j m n) =
      ((27 : ℤ)^(m+n))^2 * defect (times i m (times j n (signature p l))) := by
  have size : ((req i j m n).map (send p)).length ≤ 4 := by simpa using fit ht
  unfold readTest graphTest
  rw [wireDefect _ _ _ (reqProper inj i j m n) size,timesEq,timesEq]
  simp only [req,List.length_append,List.length_replicate,
    List.map_append,List.map_replicate,List.append_assoc]

theorem reqCompare {p : Port → V} (inj : Function.Injective p) (l k : List (Edge V))
    {i j : Contact} {m n : ℕ} (ht : Test (req i j m n)) :
    readTest p l (req i j m n) = readTest p k (req i j m n) ↔
    defect (times i m (times j n (signature p l))) =
    defect (times i m (times j n (signature p k))) := by
  rw [reqFormula inj l ht,reqFormula inj k ht]
  exact mul_right_inj' (by positivity)

theorem simplePanel {p : Port → V} (inj : Function.Injective p) (l k : List (Edge V)) :
    (∀ t, Test t → readTest p l t = readTest p k t) ↔ exteriorEqual p l k := by
  rw [← panel_iff inj]
  constructor
  · intro h
    have g {i j : Contact} {m n : ℕ} (ht : Test (req i j m n)) :=
      (reqCompare inj l k ht).mp (h _ ht)
    exact ⟨fun n hn m hm => g (.xw m n hm hn),fun n hn m hm => g (.yz m n hm hn),
      g .xy,g .xz⟩
  · rintro ⟨a,b,c,d⟩ _ ht
    cases ht with
    | xw m n hm hn => exact (reqCompare inj l k (.xw m n hm hn)).mpr (a n hn m hm)
    | yz m n hm hn => exact (reqCompare inj l k (.yz m n hm hn)).mpr (b n hn m hm)
    | xy => exact (reqCompare inj l k .xy).mpr c
    | xz => exact (reqCompare inj l k .xz).mpr d

end Four
end ForestWords

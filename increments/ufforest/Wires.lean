import Bundles
namespace ForestWords
variable {V W : Type}

lemma scoreMap (p : V → W) (R : Reln W) (l w : List (Edge V)) :
    score R (l.map (send p)) (w.map (send p)) = score (pull p R) l w := by
  induction l generalizing R with
  | nil => exact force_pull R p w
  | cons e l ih =>
    rw [List.map_cons,score_cons,score_cons,ih,ih]
    rfl

lemma cleanPerm {l t : List (Edge V)} (h : l.Perm t) (cl : clean l) : clean t :=
  ⟨fun e he => cl.1 e (h.mem_iff.mpr he),(h.map lab).nodup_iff.mp cl.2⟩

lemma cleanMap {p : V → W} (hp : Function.Injective p) {l : List (Edge V)}
    (h : clean l) : clean (l.map (send p)) := by
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact fun q => h.1 _ ha (hp q)
  · have inj : Function.Injective (Sym2.map p) := by
      intro a b eq
      induction a using Sym2.ind with | _ x y =>
      induction b using Sym2.ind with | _ u v =>
      change s(p x,p y) = s(p u,p v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨j,k⟩|⟨j,k⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hp j,hp k⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hp j,hp k⟩)
    have eq : lab ∘ send p = (Sym2.map p) ∘ lab := by funext x; rfl
    rw [List.map_map,eq,← List.map_map]
    exact h.2.map inj

/-- The size parameter bounds the number of labelled contacts, not the
order of the input graph. Each contact gets three private vertices. -/
abbrev Space (V : Type) (b : ℕ) := V ⊕ (Fin b × Fin 3)
def liftV {b : ℕ} (x : V) : Space V b := .inl x
def liftL (b : ℕ) (l : List (Edge V)) := l.map (send (liftV (b := b)))

variable {b : ℕ}

def node (i : Fin b) (j : Fin 3) : Space V b := .inr (i,j)
def wire (b : ℕ) (l : List (Edge V)) : List (Edge V) → List (Edge (Space V b))
  | [] => liftL b l
  | e::t => if h : t.length < b then
      bundle (send liftV e) (node ⟨t.length,h⟩ 0) (node ⟨t.length,h⟩ 1)
        (node ⟨t.length,h⟩ 2) (wire b l t) else liftL b l

lemma missesLift (i : Fin b) (j : Fin 3) (l : List (Edge V)) :
    misses (node i j) (liftL b l) := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  constructor <;> intro h <;> cases h

lemma missesWire (i : Fin b) (j : Fin 3) (l t : List (Edge V)) (hi : t.length ≤ i.val) :
    misses (node i j) (wire b l t) := by
  induction t with
  | nil => exact missesLift _ _ _
  | cons e t ih =>
    rw [List.length_cons] at hi
    have h : t.length < b := by omega
    rw [wire,dif_pos h]
    have diff (k : Fin 3) : (node ⟨t.length,h⟩ k : Space V b) ≠ node i j := by
      intro eq
      have v := congrArg (fun x : Fin b × Fin 3 => x.1.val) (Sum.inr.inj eq)
      exact (show t.length ≠ i.val by omega) v
    have a : (send liftV e).1 ≠ node i j := fun h => by cases h
    have z : (send liftV e).2 ≠ node i j := fun h => by cases h
    exact (((ih (by omega)).leg (e := send liftV e) a z (diff 2)).leg
      (e := send liftV e) a z (diff 1)).leg (e := send liftV e) a z (diff 0)

def proper (t : List (Edge V)) := ∀ e ∈ t, e.1 ≠ e.2

theorem wireClean {l t : List (Edge V)} (cl : clean l) (pr : proper t)
    (ht : t.length ≤ b) : clean (wire b l t) := by
  induction t with
  | nil => exact cleanMap (show Function.Injective (liftV (V := V) (b := b)) from
      fun _ _ eq => Sum.inl.inj eq) cl
  | cons e t ih =>
    rw [List.length_cons] at ht
    have h : t.length < b := by omega
    rw [wire,dif_pos h]
    have ne : (send (liftV (b := b)) e).1 ≠ (send liftV e).2 :=
      fun eq => pr e (by simp) (Sum.inl.inj eq)
    have old := ih (fun a ha => pr a (List.mem_cons_of_mem _ ha)) (by omega)
    refine cleanBundle old (missesWire _ _ _ _ le_rfl) (missesWire _ _ _ _ le_rfl)
      (missesWire _ _ _ _ le_rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ne <;>
      simp [send,liftV,node]

theorem wireScore (l t w : List (Edge V)) (pr : proper t) (ht : t.length ≤ b) :
    score Eq (wire b l t) (liftL b w) = 27^t.length * score Eq (t ++ l) w := by
  induction t generalizing w with
  | nil =>
    have inj : Function.Injective (liftV (V := V) (b := b)) := fun _ _ eq => Sum.inl.inj eq
    simp only [wire,liftL,scoreMap,pullEq _ inj,List.nil_append,List.length_nil,pow_zero,one_mul]
  | cons e t ih =>
    rw [List.length_cons] at ht
    have h : t.length < b := by omega
    rw [wire,dif_pos h]
    have ne : (send (liftV (b := b)) e).1 ≠ (send liftV e).2 :=
      fun eq => pr e (by simp) (Sum.inl.inj eq)
    have old := fun w => ih w (fun a ha => pr a (List.mem_cons_of_mem _ ha)) (by omega)
    have u (j : Fin 3) := missesWire (⟨t.length,h⟩ : Fin b) j l t le_rfl
    have v (j : Fin 3) := missesLift (⟨t.length,h⟩ : Fin b) j w
    have k := bundleCount (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
      (by simp [node]) (by simp [node]) (by simp [node])
      (by simp [send,liftV,node]) (by simp [send,liftV,node]) (by simp [send,liftV,node])
      (by simp [send,liftV,node]) (by simp [send,liftV,node]) (by simp [send,liftV,node]) ne
    rw [k,optional eqEquiv,List.cons_append,optional eqEquiv,old w,
        show send (liftV (b := b)) e :: liftL b w = liftL b (e::w) by rfl,old (e::w),List.length_cons]
    ring

end ForestWords

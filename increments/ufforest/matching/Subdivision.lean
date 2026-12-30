import Converse

/-!
Subdivision of every optional label at a common activity. The forced
marks have weight one throughout. Liuning Peng with OpenAI Codex
(GPT-6), using the earlier Wires and PathLink constructions.
-/
noncomputable section
namespace ForestStability.SeriesWords
open ForestWords ForestWords.Four

variable {V : Type}
def evalL (x : ℝ) : List (Edge V) → List (Edge V) → ℝ
  | [],q => score Eq [] q
  | e::l,q => evalL x l q + x * evalL x l (e::q)

lemma evalCons (x : ℝ) (e : Edge V) (l w : List (Edge V)) :
    evalL x (e::l) w = evalL x l w + x * evalL x l (e::w) := by rw [evalL]

lemma atUnit (l q : List (Edge V)) : evalL 1 l q = score Eq l q := by
  induction l generalizing q with
  | nil => rfl
  | cons e l ih => rw [evalL,optional eqEquiv,ih,ih,Nat.cast_add,one_mul]

lemma perm (x : ℝ) (l : List (Edge V)) {p q : List (Edge V)} (h : p.Perm q) :
    evalL x l p = evalL x l q := by
  induction l generalizing p q with
  | nil => exact congrArg Nat.cast (score_perm eqEquiv [] h)
  | cons e l ih => rw [evalL,evalL,ih h,ih (h.cons e)]

lemma extend (x : ℝ) (m : V) (p r l : List (Edge V)) (hl : misses m l)
    (base : ∀ w : List (Edge V), misses m w → score Eq [] (p ++ w) = score Eq [] (r ++ w)) :
    ∀ w : List (Edge V), misses m w → evalL x l (p ++ w) = evalL x l (r ++ w) := by
  induction l with
  | nil =>
    intro w hw
    rw [evalL,evalL,base w hw]
  | cons e l ih =>
    intro w hw
    have he := hl e (by simp)
    have tail : misses m l := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have comm (t : List (Edge V)) : evalL x l (e :: (t ++ w)) = evalL x l (t ++ e :: w) :=
      perm x l List.perm_middle.symm
    rw [evalL,evalL,ih tail w hw,comm p,comm r,ih tail _ (hw.cons he.1 he.2)]

lemma path {l w : List (Edge V)} {e : Edge V} {m : V} (z : ℝ)
    (hl : misses m l) (hw : misses m w) (x : e.1 ≠ m) (y : e.2 ≠ m) (ne : e.1 ≠ e.2) :
    evalL z (leg e m ++ l) w = (1+2*z)*evalL z l w + z^2 * evalL z l (e::w) := by
  let a : Edge V := (e.1,m)
  let b : Edge V := (m,e.2)
  let A := {z : V | z ≠ m}
  have ha : localEq A (glue Eq a) Eq := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,a,hu,Ne.symm hv]
  have hb : localEq A (glue Eq b) Eq := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,b,hu,Ne.symm hv]
  have hc : localEq A (glue (glue Eq a) b) (glue Eq e) := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,a,b,hu,Ne.symm hv,x,x.symm,y,y.symm,ne,ne.symm]
  have move1 (w : List (Edge V)) (hw : misses m w) : score Eq [] (a::w) = score Eq [] w := by
    rw [force_first eqEquiv,if_neg (show a.1 ≠ a.2 from x)]
    exact ha.semantic (glue_equiv eqEquiv _) eqEquiv (by intro _ h; cases h) hw
  have move2 (w : List (Edge V)) (hw : misses m w) : score Eq [] (b::w) = score Eq [] w := by
    rw [force_first eqEquiv,if_neg (show b.1 ≠ b.2 from y.symm)]
    exact hb.semantic (glue_equiv eqEquiv _) eqEquiv (by intro _ h; cases h) hw
  have move3 (w : List (Edge V)) (hw : misses m w) : score Eq [] (a::b::w) = score Eq [] (e::w) := by
    have u : ¬glue Eq a b.1 b.2 := by simp [glue,a,b,x.symm,y.symm,ne]
    rw [force_first eqEquiv,if_neg (show a.1 ≠ a.2 from x),
      force_first (glue_equiv eqEquiv a),if_neg u,force_first eqEquiv,if_neg ne]
    exact hc.semantic (glue_equiv (glue_equiv eqEquiv _) _) (glue_equiv eqEquiv _) (by intro _ h; cases h) hw
  have u : evalL z l (a::w) = evalL z l w := extend z m [a] [] l hl move1 w hw
  have v : evalL z l (b::w) = evalL z l w := extend z m [b] [] l hl move2 w hw
  have k : evalL z l (b::a::w) = evalL z l (e::w) :=
    (perm z l (List.Perm.swap a b w)).trans (extend z m [a,b] [e] l hl move3 w hw)
  change evalL z (a::b::l) w = _
  rw [evalL,evalL,evalCons z b l (a::w),u,v,k]
  ring

def stretch (b : ℕ) : List (Edge V) → List (Edge (Space V b))
  | [] => []
  | e::l => if h : l.length < b then
      leg (send liftV e) (node ⟨l.length,h⟩ 0) ++ stretch b l else []

variable {b : ℕ}
lemma missesStretch (i : Fin b) (l : List (Edge V)) (hi : l.length ≤ i.val) :
    misses (node i 0) (stretch b l) := by
  induction l with
  | nil => intro e h; simp [stretch] at h
  | cons e l ih =>
    rw [List.length_cons] at hi
    have h : l.length < b := by omega
    rw [stretch,dif_pos h]
    exact (ih (by omega)).leg (by simp [send,liftV,node]) (by simp [send,liftV,node])
      (fun eq => (show l.length ≠ i.val by omega)
        (congrArg (fun p : Fin b × Fin 3 => p.1.val) (Sum.inr.inj eq)))

lemma properStretch (l : List (Edge V)) (h : l.length ≤ b) : proper (stretch b l) := by
  induction l with
  | nil => intro e he; simp [stretch] at he
  | cons e l ih =>
    rw [List.length_cons] at h
    rw [stretch,dif_pos (show l.length < b by omega)]
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · simp only [leg,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl <;> simp [send,liftV,node]
    exact ih (by omega) _ hf

def attenuate (z : ℝ) := z^2/(1+2*z)

lemma valueStretch (z : ℝ) (pos : 0 < z) (l w : List (Edge V))
    (pr : proper l) (h : l.length ≤ b) :
    evalL z (stretch b l) (liftL b w) = (1+2*z)^l.length * evalL (attenuate z) l w := by
  induction l generalizing w with
  | nil =>
    have inj : Function.Injective (liftV (V := V) (b := b)) := fun _ _ eq => Sum.inl.inj eq
    have start : score Eq [] (liftL b w) = score Eq [] w := by
      simpa only [liftL,List.map_nil,pullEq _ inj] using scoreMap (liftV (b := b)) Eq [] w
    rw [stretch,evalL,evalL,start,List.length_nil,pow_zero,one_mul]
  | cons e l ih =>
    rw [List.length_cons] at h
    have k : l.length < b := by omega
    have v : (send (liftV (b := b)) e).1 ≠ (send liftV e).2 :=
      fun eq => pr e (by simp) (Sum.inl.inj eq)
    have old := fun w => ih w (fun a ha => pr a (List.mem_cons_of_mem _ ha)) (by omega)
    rw [stretch,dif_pos k,path z (missesStretch ⟨l.length,k⟩ l le_rfl)
      (missesLift _ _ w) (by simp [send,liftV,node]) (by simp [send,liftV,node]) v,old w,
      show send (liftV (b := b)) e :: liftL b w = liftL b (e::w) by rfl,old (e::w),
      List.length_cons,pow_succ,evalCons (attenuate z) e l w]
    have nz : 1+2*z ≠ 0 := by positivity
    unfold attenuate
    field_simp
    ring

def At (z : ℝ) : Prop := ∀ (V : Type) [Fintype V] (l : List (Edge V)) (e f : Edge V),
  proper l → clean [e,f] →
  evalL z l [] * evalL z l [e,f] ≤ evalL z l [e] * evalL z l [f]

lemma start (h : AllForests) : At 1 := by
  intro V _ l e f pr cl
  simp only [atUnit]
  exact_mod_cast list_bound h l e f pr cl

theorem transport {z : ℝ} (pos : 0 < z) (h : At z) : At (attenuate z) := by
  intro V _ l e f pr cl
  let b := l.length
  have inj : Function.Injective (liftV (V := V) (b := b)) := fun _ _ eq => Sum.inl.inj eq
  have c : clean (liftL b [e,f]) := cleanMap inj cl
  have k := h (Space V b) (stretch b l) (send liftV e) (send liftV f)
    (properStretch _ le_rfl) c
  change evalL z (stretch b l) (liftL b []) * evalL z (stretch b l) (liftL b [e,f]) ≤
    evalL z (stretch b l) (liftL b [e]) * evalL z (stretch b l) (liftL b [f]) at k
  simp only [valueStretch z pos l _ pr (show l.length ≤ b from le_rfl)] at k
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((1+2*z)^l.length) (evalL (attenuate z) l [e])] at k
  exact le_of_mul_le_mul_left k (by positivity)
end ForestStability.SeriesWords

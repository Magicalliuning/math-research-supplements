import RationalMesh

/-! Mixed product evaluations on four mesh nodes, in Gaussian rational
arithmetic. The first two nodes and the last two need not coincide. -/
open Matrix
namespace Qutrit.Exact

def nodeVec {n : ℕ} (a : Node n) (i : Fin 3) : Gauss := (offset a (i,false),offset a (i,true))

def pairQ {n : ℕ} (a b : Node n) : QKet :=
  fun i => times (nodeVec a i.1) (nodeVec b i.2)

theorem column_pair {n : ℕ} (a b : Node n) :
    column (pairQ a b) = productVec (vec (point a)) (vec (point b)) := by
  funext i
  rw [column,pairQ,embed_mul]; rfl

def crossQ {n : ℕ} (f : QCols) (w : QSpec) (a b c d : Node n) : ℚ :=
  ∑ i, w i * (times (innerQ (f i) (pairQ a b)) (innerQ (pairQ c d) (f i))).1

theorem cross_trace (v x y : Ket) :
    tr (outer v * vecMulVec x (star y)) = (overlap v x * overlap y v).re := by
  change (outer v * vecMulVec x (star y)).trace.re = _
  rw [outer,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm v (star y)]
  rfl

theorem cross_cast {n : ℕ} (f : QCols) (w : QSpec) (a b c d : Node n) :
    (crossQ f w a b c d : ℝ) = pairing (assemble (columns f) (cast w))
      (crossOp (point a) (point b) (point c) (point d)) := by
  change _ = tr (_ * _)
  rw [assemble,Matrix.sum_mul,map_sum,crossQ,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,map_smul,smul_eq_mul,crossOp,cross_trace,Rat.cast_mul,
    ← embed_re,embed_mul,embed_inner,embed_inner,column_pair,column_pair]
  rfl

def MeshQ (f : QCols) (w : QSpec) (n : ℕ) : Prop :=
  ∀ a b c d : Node n, Valid a → Valid b → Valid c → Valid d →
    Near a c → Near b d → 0 ≤ crossQ f w a b c d

instance (f : QCols) (w : QSpec) (n : ℕ) : Decidable (MeshQ f w n) := by
  unfold MeshQ
  refine @Fintype.decidableForallFintype _ _ (fun a => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun b => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun c => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun d => ?_) _
  infer_instance

theorem mesh_cast (f : QCols) (w : QSpec) (n : ℕ) :
    MeshQ f w n ↔ MeshPass (pairing (assemble (columns f) (cast w))) n := by
  constructor
  · intro h a ha b hb c hc d hd h1 h2
    obtain ⟨a',ha',rfl⟩ := mesh_point ha
    obtain ⟨b',hb',rfl⟩ := mesh_point hb
    obtain ⟨c',hc',rfl⟩ := mesh_point hc
    obtain ⟨d',hd',rfl⟩ := mesh_point hd
    rw [← cross_cast]
    exact_mod_cast h a' b' c' d' ha' hb' hc' hd' ((near_iff ..).mpr h1) ((near_iff ..).mpr h2)
  · intro h a b c d ha hb hc hd h1 h2
    have he := h _ ((valid_iff a).mp ha) _ ((valid_iff b).mp hb)
      _ ((valid_iff c).mp hc) _ ((valid_iff d).mp hd)
      ((near_iff ..).mp h1) ((near_iff ..).mp h2)
    rw [← cross_cast] at he
    exact_mod_cast he

#print axioms cross_cast
#print axioms mesh_cast
end Qutrit.Exact

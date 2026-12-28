import Attach

namespace Border
open Shadow Lens Mesh Real
noncomputable section

def inward (u v : P) : Form := ⟨u.y-v.y,v.x-u.x,u.x*v.y-v.x*u.y⟩

theorem inwardEval (u v x : P) : (inward u v).eval x = Shadow.turn u v x := by
  simp only [Form.eval,inward,Shadow.turn];ring

def expose (u v w : P) : Form :=
  let f := inward u v
  let g := inward v w
  ⟨f.a+g.a,f.b+g.b,f.d+g.d⟩

theorem exposeEval (u v w x : P) :
    (expose u v w).eval x = Shadow.turn u v x + Shadow.turn v w x := by
  simp only [Form.eval,expose,inward,Shadow.turn];ring

theorem exposePos {u v w x : P} (h : 0 < Shadow.turn u v w)
    (l : 0 ≤ Shadow.turn u v x) (d : 0 ≤ Shadow.turn v w x) (ne : x≠v) :
    (expose u v w).eval v < (expose u v w).eval x := by
  rw [exposeEval,exposeEval,show Shadow.turn u v v=0 by simp [Shadow.turn,mul_comm],
    show Shadow.turn v w v=0 by simp [Shadow.turn],zero_add]
  by_contra! bad
  have e : Shadow.turn u v x=0 := by linarith only [l,d,bad]
  have f : Shadow.turn v w x=0 := by linarith only [l,d,bad]
  have hd : Shadow.turn u v w * (x.x-v.x) =
      Shadow.turn v w x * (u.x-v.x) + Shadow.turn u v x * (w.x-v.x) := by
    unfold Shadow.turn;ring
  have he : Shadow.turn u v w * (x.y-v.y) =
      Shadow.turn v w x * (u.y-v.y) + Shadow.turn u v x * (w.y-v.y) := by
    unfold Shadow.turn;ring
  rw [e,f,zero_mul,zero_mul,add_zero] at hd he
  have a := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h.ne')
  have b := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.ne')
  apply ne; cases v;cases x;exact congrArg₂ P.mk a b

theorem between {a b x : P} (F G : Form) (col : Shadow.turn a b x=0)
    (ab : F.eval a < F.eval b) (ba : G.eval b < G.eval a) (bx : G.eval b < G.eval x) :
    F.eval x < F.eval b := by
  have eq : (F.eval b-F.eval x)*(G.eval a-G.eval b) =
      (F.eval b-F.eval a)*(G.eval x-G.eval b) +
      (F.b*G.a-F.a*G.b)*Shadow.turn a b x := by
    simp only [Form.eval,Shadow.turn];ring
  rw [col,mul_zero,add_zero] at eq
  exact sub_pos.mp (pos_of_mul_pos_left (eq.symm ▸ mul_pos (sub_pos.mpr ab) (sub_pos.mpr bx))
    (sub_pos.mpr ba).le)

variable {ι κ : Type} {v : ι → V} {r : Rim v κ}
def spike (r : Rim v κ) (a : κ) := expose (pt r (r.prev a)) (pt r a) (pt r (r.next a))

theorem spikes (inj : Function.Injective (pt r)) {a b : κ} (ne : b≠a) :
    (spike r a).eval (pt r a) < (spike r a).eval (pt r b) :=
  exposePos (r.ccw a) (r.left a _) (r.right a _) (fun h => ne (inj h))

theorem noThird (inj : Function.Injective (pt r)) (a b : κ)
    (u : b≠a) (w : b≠r.next a) : 0 < Shadow.turn (pt r a) (pt r (r.next a)) (pt r b) := by
  have ne : r.next a≠a := by
    intro h
    have g := r.ccw a
    rw [h] at g;simp [Shadow.turn,mul_comm] at g
  have l : 0 ≤ Shadow.turn (pt r a) (pt r (r.next a)) (pt r b) := r.right a _
  by_contra! bad
  have e := le_antisymm bad l
  have f : Shadow.turn (pt r a) (pt r b) (pt r (r.next a))=0 := by
    unfold Shadow.turn at e ⊢;linarith only [e]
  exact (between _ _ e (spikes inj ne) (spikes inj ne.symm) (spikes inj w)).not_ge
    (between _ _ f (spikes inj u) (spikes inj u.symm) (spikes inj w.symm)).le

theorem edgeNe (r : Rim v κ) (a : κ) : pt r a≠pt r (r.next a) := by
  intro e
  have h : 0 < Shadow.turn (pt r (r.prev a)) (pt r a) (pt r (r.next a)) := r.ccw a
  rw [e] at h;simp [Shadow.turn,mul_comm] at h

end
end Border

import Bank
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.EquivFin

namespace Words6

def bits6 (a b c d e f : Bool) : Mask :=
  ⟨(if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)
   + (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0), by
    split_ifs <;> decide⟩

def encode (h : Fin 6 → Bool) := bits6 (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
def bit (m : Mask) (i : Fin 6) := m.val.testBit i.val

private theorem six_bits : ∀ a b c d e f, let m := bits6 a b c d e f
    bit m 0 = a ∧ bit m 1 = b ∧ bit m 2 = c ∧
    bit m 3 = d ∧ bit m 4 = e ∧ bit m 5 = f := by decide +kernel

theorem bit_encode (h : Fin 6 → Bool) (i : Fin 6) : bit (encode h) i = h i := by
  obtain ⟨a,b,c,d,e,f⟩ := six_bits (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

theorem encode_bit : ∀ m : Mask, encode (bit m) = m := by decide +kernel

abbrev Label := Equiv.Perm (Fin 6)
def rename (p : Label) (m : Mask) := encode (fun i => bit m (p i))

theorem bit_rename (p : Label) (m : Mask) (i : Fin 6) :
    bit (rename p m) i = bit m (p i) := bit_encode _ _

theorem undo (p : Label) (m : Mask) : rename p.symm (rename p m) = m := by
  unfold rename
  simp only [bit_encode,Equiv.apply_symm_apply,encode_bit]

theorem rename_inj (p : Label) : Function.Injective (rename p) := by
  intro a b h
  simpa only [undo] using congrArg (rename p.symm) h

theorem Real.relabel {S T : Mask → Prop} (h : Real S) (p : Label)
    (inc : ∀ m, T m → S (rename p m)) : Real T := by
  let f : Subtype T → Subtype S := fun m => ⟨rename p m.val,inc _ m.property⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (rename_inj p (congrArg Subtype.val e))
  obtain ⟨B,X,Y,hx,hy,g⟩ := h
  refine ⟨B,fun i => X (p.symm i),fun r => Y (f r),
    ⟨fun i => hx.1 _, fun i j ne => hx.2 _ _ (p.symm.injective.ne ne)⟩,
    ⟨fun r => hy.1 _, fun i j ne => hy.2 _ _ (inj.ne ne)⟩,?_⟩
  intro i r
  have t := g (p.symm i) (f r)
  have E : incidence (p.symm i) (f r).val ↔ incidence i r.val := by
    change bit (rename p r.val) (p.symm i) = true ↔ bit r.val i = true
    rw [bit_rename,Equiv.apply_symm_apply]
  exact ⟨t.1,E.symm.trans t.2⟩

theorem Real.sub {S T : Mask → Prop} (h : Real S) (inc : ∀ m, T m → S m) : Real T := by
  apply h.relabel (Equiv.refl _)
  intro m hm
  change S (encode (bit m))
  rw [encode_bit]
  exact inc _ hm

#print axioms Real.relabel
end Words6

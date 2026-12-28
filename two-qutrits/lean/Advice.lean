import CapInput
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

abbrev Hints := Std.HashMap ℤ ℕ
def hintData (s : String) : Hints := (s.splitOn "\n").foldl (fun m l => match parseInts l with
  | [a,b] => m.insert a b.toNat
  | _ => m) {}
def centroidKey (a b c : Z3) : ℤ :=
  4096*(a 1+b 1+c 1)+a 2+b 2+c 2
def advised (k : ℕ) (B : Band) (D : Array CapRow) (m : Hints) : Leaf := fun a b c =>
  (decide (B.lo=cut k) && innerZ k a && innerZ k b && innerZ k c) ||
    match m[centroidKey a b c]? with
    | none => false
    | some i =>
      match D[i]? with
      | none => false
      | some r => allHit r a b c
def confirm (k : ℕ) (B : Band) (D : List CapRow) (m : Hints) : Bool :=
  fill (advised k B D.toArray m) 10 rootA rootB rootC

theorem advice_sound (k : ℕ) (B : Band) (D : List CapRow) (m : Hints) (a b c : Z3)
    (h : advised k B D.toArray m a b c) : capLeaf k B D a b c := by
  rw [advised,Bool.or_eq_true] at h
  rw [capLeaf,Bool.or_eq_true]
  rcases h with h|h
  · exact Or.inl h
  right
  rw [List.any_eq_true]
  split at h
  · contradiction
  next i =>
    split at h
    · contradiction
    next r hr =>
      rw [List.getElem?_toArray] at hr
      exact ⟨r,List.mem_of_getElem? hr,h⟩

theorem fill_imp {f g : Leaf} (h : ∀ a b c, f a b c → g a b c) (d : ℕ) (a b c : Z3) :
    fill f d a b c → fill g d a b c := by
  induction d generalizing a b c with
  | zero => exact h a b c
  | succ d ih =>
    simp only [fill,Bool.or_eq_true,Bool.and_eq_true]
    rintro (he|⟨he,⟨⟨h1,h2⟩,h3⟩,h4⟩)
    · exact Or.inl (h _ _ _ he)
    exact Or.inr ⟨he,⟨⟨ih _ _ _ h1,ih _ _ _ h2⟩,ih _ _ _ h3⟩,ih _ _ _ h4⟩

theorem confirm_ok {k : ℕ} {B : Band} {D : List CapRow} {m : Hints}
    (h : confirm k B D m) : capCover k B D :=
  fill_imp (advice_sound k B D m) 10 _ _ _ h

end
end Wave.Edge

#print axioms Wave.Edge.confirm_ok

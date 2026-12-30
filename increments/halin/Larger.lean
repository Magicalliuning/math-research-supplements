import Upper

/-!
An extension result for larger palettes. The exterior can be any simple
graph with a marked cubic vertex, provided it already has a star colouring.
-/
namespace Halin
variable {V K : Type}
def point (K : Type) : Side Unit I K :=
  ⟨fun _ _ _ => False, fun h => h, fun _ => ()⟩

def rename (p : Piece) (σ : C → K) : Side Nat I K where
  arc x a y := ∃ b, p.arc x b y ∧ σ b = a
  rev := by
    rintro x a y ⟨b,e,h⟩
    exact ⟨b,p.rev e,h⟩
  p := p.p

theorem lift_profile {p : Piece} {allow : I → I → Prop} (h : Profile p allow)
    (s : Side V I K) (c : I → K) (hc : Function.Injective c)
    (old : Star (Join s (point K) c))
    (σ : C → K) (hs : Function.Injective σ) (eq : ∀ i, σ (base i) = c i)
    (stop : ∀ i j, allow i j → ¬s.has c (s.p i) (c j)) :
    Star (Join s (rename p σ) c) := by
  have pt (i : I) : (point K).has c () (c i) := .inr ⟨i,rfl,rfl⟩
  obtain ⟨r,_,f,_,m,_⟩ := (cut_iff _ _ _ hc).mp old
  have ext : Function.Injective s.p := by
    intro i j v
    by_contra n
    exact m i j (hc.ne n) v (pt j) (pt i)
  have has {x a} (d : (rename p σ).has c x (σ a)) : p.has base x a := by
    rcases d with ⟨y,b,g,z⟩|⟨i,u,v⟩
    · rw [hs z] at g
      exact .inl ⟨_,g⟩
    · exact .inr ⟨i,u,hs ((eq i).trans v)⟩
  apply (cut_iff _ _ _ hc).mpr
  refine ⟨r,⟨?_,?_,?_⟩,?_,?_,separated ext _ _,separated (u:=rename p σ) h.sep _ _⟩
  · rintro x a y z ⟨b,g,rfl⟩ ⟨d,k,v⟩
    rw [hs v] at k
    exact h.ready.proper g k
  · rintro i y ⟨b,g,d⟩
    rw [hs (d.trans (eq i).symm)] at g
    exact h.ready.free _ _ g
  · rintro x a y b z ne ⟨k,g,rfl⟩ ⟨l,d,rfl⟩ u v
    exact h.ready.guard (mt (congrArg σ) ne) g d (has u) (has v)
  · rintro i b ne l (⟨y,a,g,rfl⟩|⟨j,_,rfl⟩)
    · obtain ⟨j,rfl⟩ := h.main i _ (.inl ⟨y,g⟩)
      rw [eq] at l ne
      exact f i _ ne l (pt j)
    · exact f i _ ne l (pt j)
  · rintro i b ne ⟨y,⟨a,d,rfl⟩,k⟩ z
    obtain ⟨j,rfl⟩ := h.main i _ (.inl ⟨y,d⟩)
    rw [eq] at z ne
    rw [← eq] at k
    exact stop i j (h.short i j (mt (congrArg c) ne) ⟨_,d,has k⟩) z

theorem align_large (ι : C → K) (hι : Function.Injective ι)
    (c : I → K) (hc : Function.Injective c) :
    ∃ σ : C → K, Function.Injective σ ∧ ∀ i, σ (base i) = c i := by
  classical
  let a := Equiv.swap (ι (base 0)) (c 0) ∘ ι
  have ha : Function.Injective a := (Equiv.injective _).comp hι
  have h0 : a (base 0) = c 0 := Equiv.swap_apply_left ..
  let b := Equiv.swap (a (base 1)) (c 1) ∘ a
  have hb : Function.Injective b := (Equiv.injective _).comp ha
  have h1 : b (base 1) = c 1 := Equiv.swap_apply_left ..
  have b0 : b (base 0) = c 0 := by
    change Equiv.swap _ _ (a (base 0)) = _
    rw [Equiv.swap_apply_of_ne_of_ne (ha.ne (base_inj.ne (by decide : (0:I) ≠ 1)))
      (by rw [h0]; exact hc.ne (by decide : (0:I) ≠ 1)),h0]
  refine ⟨Equiv.swap (b (base 2)) (c 2) ∘ b,(Equiv.injective _).comp hb,?_⟩
  intro i
  have aux (j : I) (hj : j ≠ 2) (e : b (base j) = c j) :
      Equiv.swap (b (base 2)) (c 2) (b (base j)) = c j := by
    rw [Equiv.swap_apply_of_ne_of_ne (hb.ne (base_inj.ne hj))
      (by rw [e]; exact hc.ne hj),e]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact aux 0 (by decide) b0
  · exact aux 1 (by decide) h1
  · exact Equiv.swap_apply_left ..

theorem replace_large (ι : C → K) (hι : Function.Injective ι)
    (s : Side V I K) (c : I → K) (hc : Function.Injective c)
    (old : Star (Join s (point K) c)) :
    ∃ σ : C → K, Function.Injective σ ∧ (∀ i, σ (base i) = c i) ∧
      (Star (Join s (rename (Six.inside fA) σ) c) ∨
       Star (Join s (rename (Six.inside fB) σ) c)) := by
  obtain ⟨σ,hs,eq⟩ := align_large ι hι c hc
  refine ⟨σ,hs,eq,?_⟩
  by_cases d : s.has c (s.p 2) (c 1)
  · refine Or.inr (lift_profile profileB s c hc old σ hs eq ?_)
    rintro _ _ ⟨rfl,rfl⟩
    exact ((cut_iff _ _ _ hc).mp old).2.2.2.2.2 2 1 (hc.ne (by decide)) rfl d
  · refine Or.inl (lift_profile profileA s c hc old σ hs eq ?_)
    rintro _ _ ⟨rfl,rfl⟩
    exact d

theorem six_palette (s : Side V I (Fin 6)) (c : I → Fin 6)
    (hc : Function.Injective c) (old : Star (Join s (point (Fin 6)) c)) :
    ∃ σ : C → Fin 6, Function.Injective σ ∧ (∀ i, σ (base i) = c i) ∧
      (Star (Join s (rename (Six.inside fA) σ) c) ∨
       Star (Join s (rename (Six.inside fB) σ) c)) :=
  replace_large Fin.castSucc (fun _ _ h => Fin.ext (congrArg (fun k : Fin 6 => k.val) h)) s c hc old
end Halin
#print axioms Halin.replace_large
#print axioms Halin.six_palette

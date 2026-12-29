import PartCost

/-! Erasing the two test observations at a single old vertex still
identifies the distinguished partition below the edge threshold. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n b a q : ℕ} {c : Fin n → Fin a} {f : Fin a → Fin n}

theorem except_one (h : Wide c b) (hf : Function.RightInverse f c) (ha : Odd a) (h2 : 2 ≤ a)
    (g : Fin n → Fin q) (he : internal (graph c) (Setoid.ker g)+1 < b)
    (z : Fin n) (ho : ∀ x, x≠z → ∀ j, Odd ((probe c f x j).image g).card) :
    Setoid.ker g = Setoid.ker c := by
  choose w hw hwz hc using fun i => clean_away h he i z
  have dis (x : Fin n) (hx : x≠z) : g x ∉ (other c (c x)).image g := by
    let i := c x
    have hn : g (w i) ∉ (other c i).image g := by
      rintro hh
      obtain ⟨y,hy,hyu⟩ := mem_image.mp hh
      exact hc i ⟨y,show c (w i) ≠ c y by rw [hw i];exact ((other_mem _ _).mp hy).symm,hyu.symm⟩
    have hh := ho (w i) (hwz i) false
    rw [probe,hw i] at hh
    have hi := image_insert_odd (w i) (other c i) g hh
    exact fun hy => hn (hi.mpr ((image_insert_odd x (other c i) g (ho x hx false)).mp hy))
  have agree (x y : Fin n) (e : g x=g y) : c x=c y := by
    by_contra hn
    by_cases hx : x=z
    · have hy : y≠z := fun hz => hn (congrArg c (hx.trans hz.symm))
      exact dis y hy (mem_image.mpr ⟨x,(other_mem _ _).mpr hn,e⟩)
    exact dis x hx (mem_image.mpr ⟨y,(other_mem _ _).mpr (Ne.symm hn),e.symm⟩)
  let l := fun i => g (f i)
  have hi : Function.Injective l := fun i j e =>
    (hf i).symm.trans ((agree _ _ e).trans (hf j))
  have same (x : Fin n) (hx : x≠z) : l (c x)=g x := by
    have hmem := (image_insert_odd (f (c x)) (insert x (other c (c x))) g
      (ho x hx true)).mpr (ho x hx false)
    rw [image_insert,mem_insert] at hmem
    refine hmem.resolve_right ?_
    intro hh
    obtain ⟨y,hy,ee⟩ := mem_image.mp hh
    exact ((other_mem _ _).mp hy) ((agree _ _ ee).trans (hf _))
  have last : l (c z)=g z := by
    by_contra hz
    let R := univ.image l
    have hnew : g z ∉ R := by
      intro hh
      obtain ⟨i,_,e⟩ := mem_image.mp hh
      have h0 : i=c z := (hf i).symm.trans (agree _ _ e)
      exact hz (h0 ▸ e)
    have existsi : ∃ i : Fin a, i≠c z := by
      let : Nontrivial (Fin a) := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [Fintype.card_fin];omega)
      exact exists_ne _
    obtain ⟨i,hn⟩ := existsi
    have hu : (probe c f (w i) false).image g = insert (g z) R := by
      rw [probe,hw]
      ext y
      constructor
      · intro hmem
        obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
        by_cases hx : x=z
        · exact mem_insert.mpr (Or.inl (congrArg g hx))
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨c x,mem_univ _,same x hx⟩))
      intro hmem
      rcases mem_insert.mp hmem with rfl|hmem
      · exact mem_image.mpr ⟨z,mem_insert_of_mem ((other_mem _ _).mpr hn.symm),rfl⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hmem
      refine mem_image.mpr ⟨w j,?_,?_⟩
      · by_cases hj : j=i
        · subst j;exact mem_insert_self _ _
        exact mem_insert_of_mem ((other_mem _ _).mpr (by rwa [hw]))
      rw [← same _ (hwz j),hw]
    have hh := ho _ (hwz i) false
    rw [hu,card_insert_of_notMem hnew,show R.card=a by
      unfold R;rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],Nat.odd_iff] at hh
    rw [Nat.odd_iff] at ha
    omega
  have allx (x) : l (c x)=g x := by
    by_cases h : x=z
    · subst x;exact last
    exact same x h
  apply Setoid.ext
  intro x y
  change g x=g y ↔ c x=c y
  rw [← allx,← allx,hi.eq_iff]

theorem two_failures (h : Wide c b) (hf : Function.RightInverse f c) (ha : Odd a) (h2 : 2 ≤ a)
    (p : Partition n) (hn : p ≠ Setoid.ker c) (he : internal (graph c) p+1 < b) (z : Fin n) :
    ∃ x, x≠z ∧ ∃ j, 2 ∣ weight p (probe c f x j) := by
  by_contra! h0
  apply hn
  rw [← ker_color p]
  apply except_one h hf ha h2 (color p) (by rw [ker_color];exact he) z
  intro x hx j
  rw [← odd_support,ker_color,Nat.odd_iff]
  have := h0 x hx j
  omega

#print axioms except_one
#print axioms two_failures
end OMA.S_half_connected_spanning_subgraphs.Tests

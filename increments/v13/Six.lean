import Short

open Set
noncomputable section
namespace V13

variable {ι : Type} {v : ι → E}

def V (v : ι → E) (i : ι) := v i-centroid (hull v)
def edge (v : ι → E) (i j : ι) := canStep (V v i) (V v j)
def climb (v : ι → E) (i j : ι) := edge v i j ∧ ‖V v j‖^2 < ‖V v i‖^2

theorem climb_ne {i j : ι} (e : climb v i j) : v i ≠ centroid (hull v) := by
  have pos := lt_of_le_of_lt (sq_nonneg _) e.2
  intro eq
  simp [V,eq] at pos

theorem edge_self (v : ι → E) (i : ι) : edge v i i := by simp [edge,canStep]

theorem joined {i j k t : ι} (a : edge v i j) (b : edge v j k) (c : edge v k t) :
    cap3 (V v i) (V v t) := by
  have mem (x) : v x ∈ hull v := subset_convexHull ℝ _ (mem_range_self x)
  exact cap_of_walk (.cons (mem i) a (.cons (mem j) b (.cons (mem k) c (.nil (mem t)))))

variable [Fintype ι]

theorem fourEdges {r : ι} (h : Shape v) (m : monoAt (hull v) (v r))
    (up : ∀ i, i ≠ r → ∃ j, climb v j i) :
    ∃ a b c d e, climb v a b ∧ climb v b c ∧ climb v c d ∧ climb v d e := by
  obtain ⟨e,low⟩ := opposite h.body (V v r) r
  change inner ℝ (V v r) (V v r) ≤ -3 * inner ℝ (V v r) (V v e) at low
  rw [real_inner_self_eq_norm_sq] at low
  have pos : 0 < ‖V v r‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (rootNe h.body m))
  have far (i) (cap : cap3 (V v i) (V v e)) : i ≠ r := by
    rintro rfl
    have q := (cap (V v i)).1
    rw [real_inner_self_eq_norm_sq] at q
    linarith only [pos,low,q]
  have idle := edge_self v
  obtain ⟨d,de⟩ := up e (far _ (joined (idle e) (idle e) (idle e)))
  obtain ⟨c,cd⟩ := up d (far _ (joined (idle d) (idle d) de.1))
  obtain ⟨b,bc⟩ := up c (far _ (joined (idle c) cd.1 de.1))
  obtain ⟨a,ab⟩ := up b (far _ (joined bc.1 cd.1 de.1))
  exact ⟨a,b,c,d,e,ab,bc,cd,de⟩

theorem spare {a b c d e : ι} (ab : climb v a b) (bc : climb v b c)
    (cd : climb v c d) (de : climb v d e) (size : Fintype.card ι ≤ 6) :
    ∀ i j, (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e) →
      j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = i := by
  classical
  let s : Finset ι := {a,b,c,d,e}
  have dab := ab.2
  have dbc := bc.2
  have dcd := cd.2
  have dde := de.2
  have ha : a ∉ ({b,c,d,e} : Finset ι) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> linarith
  have hb : b ∉ ({c,d,e} : Finset ι) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl) <;> linarith
  have hc : c ∉ ({d,e} : Finset ι) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> linarith
  have hd : d ≠ e := by rintro rfl; exact lt_irrefl _ dde
  have card : s.card = 5 := by
    unfold s
    rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc,Finset.card_pair hd]
  intro i j hi
  have thin : (Finset.univ \ s).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,card]
    omega
  by_cases y : j ∈ s
  · simp only [s,Finset.mem_insert,Finset.mem_singleton] at y
    tauto
  have miss : i ∉ s := by simpa [s] using hi
  have ji := Finset.card_le_one_iff.mp thin
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,y⟩) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,miss⟩)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ji))))


/-- A direct proof of the known seven-vertex bound. -/
theorem sevenLower {r : ι} (h : Shape v) (m : monoAt (hull v) (v r)) :
    7 ≤ Fintype.card ι := by
  by_contra! small
  have size : Fintype.card ι ≤ 6 := by omega
  obtain ⟨p,hp⟩ := works_of_mono h m
  have up (i) (ne : i ≠ r) : ∃ j, climb v j i := by
    obtain ⟨diff,w⟩ := hp i ne
    have q := (arrow_iff h i (p i)).mp w
    exact ⟨p i,(step_iff _ _ _).mp q,rise (h.inj.ne diff) q⟩
  obtain ⟨a,b,c,d,e,ab,bc,cd,de⟩ := fourEdges h m up
  have idle := edge_self v
  have escape : ∃ f, ¬groups (V v a) (V v a) (V v b) (V v f) := by
    by_contra! all
    exact noShortCover h.body a a b (climb_ne ab) (climb_ne bc) (idle a) ab.1 all
  obtain ⟨f,miss⟩ := escape
  have extra : f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro rfl; exact miss (.inl rfl)
    · rintro rfl; exact miss (.inr (.inl ab.1))
    · rintro rfl; exact miss (.inr (.inr (joined (idle b) (idle b) bc.1)))
    · rintro rfl; exact miss (.inr (.inr (joined (idle b) bc.1 cd.1)))
    · rintro rfl; exact miss (.inr (.inr (joined bc.1 cd.1 de.1)))
  have cases6 (j) := spare ab bc cd de size f j extra
  by_cases fr : f = r
  · have fa : climb v f a := by
      obtain ⟨j,jp⟩ := up a (fun ar => extra.1 (fr.trans ar.symm))
      have lt := jp.2
      have h1 := ab.2
      have h2 := bc.2
      have h3 := cd.2
      have h4 := de.2
      rcases cases6 j with q|q|q|q|q|q <;> subst j <;> first | exact jp | linarith
    apply noShortCover h.body f a b (climb_ne fa) (climb_ne bc) fa.1 ab.1
    intro i
    rcases cases6 i with q|q|q|q|q|q <;> subst i
    · exact .inr (.inl (idle a))
    · exact .inr (.inl ab.1)
    · exact .inr (.inr (joined (idle b) (idle b) bc.1))
    · exact .inr (.inr (joined (idle b) bc.1 cd.1))
    · exact .inr (.inr (joined bc.1 cd.1 de.1))
    · exact .inl rfl
  have ef : edge v e f := by
    obtain ⟨j,jp⟩ := up f fr
    rcases cases6 j with q|q|q|q|q|q <;> subst j
    · exact (miss (.inr (.inl jp.1))).elim
    · exact (miss (.inr (.inr (joined (idle b) (idle b) jp.1)))).elim
    · exact (miss (.inr (.inr (joined (idle b) bc.1 jp.1)))).elim
    · exact (miss (.inr (.inr (joined bc.1 cd.1 jp.1)))).elim
    · exact jp.1
    · exact (lt_irrefl _ jp.2).elim
  apply noShortCover h.body a b c (climb_ne ab) (climb_ne cd) ab.1 bc.1
  intro i
  rcases cases6 i with q|q|q|q|q|q <;> subst i
  · exact .inl rfl
  · exact .inr (.inl (idle b))
  · exact .inr (.inl bc.1)
  · exact .inr (.inr (joined (idle c) (idle c) cd.1))
  · exact .inr (.inr (joined (idle c) cd.1 de.1))
  · exact .inr (.inr (joined cd.1 de.1 ef))

theorem lower {n : ℕ} (h : attainable n) : 7 ≤ n := by
  obtain ⟨v,h,_,x,hx,uniq⟩ := h
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  have m : monoAt (hull v) (v r) := fun y => ⟨uniq y,by rintro rfl; exact hx⟩
  simpa using sevenLower h m

end V13

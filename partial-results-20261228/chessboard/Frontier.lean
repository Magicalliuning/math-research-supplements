import Wings

open Finset
namespace Chess

section Barrier

/-- Reading the indices from the inside towards the outside, retain exactly
    the order interval forced by the occupied positions in the previous layer. -/
def Forced (P : ℕ → ℤ → Prop) (m : ℕ) : ℕ → ℤ → Prop
  | 0, _ => True
  | k+1, y =>
    ∃ x z, x ≤ y ∧ y ≤ z ∧
      Forced P m k x ∧ P (m-1-k) x ∧ Forced P m k z ∧ P (m-1-k) z

variable (P : ℕ → ℤ → Prop) (m : ℕ)

theorem forced_interval (k : ℕ) {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : Forced P m k x) (hz : Forced P m k z) : Forced P m k y := by
  cases k with
  | zero => exact trivial
  | succ k =>
    rw [Forced] at hx hz ⊢
    obtain ⟨a,_,ha,_,ha',pa,_,_⟩ := hx
    obtain ⟨_,b,_,hb,_,_,hb',pb⟩ := hz
    exact ⟨a,b,ha.trans hxy,hyz.trans hb,ha',pa,hb',pb⟩

theorem forced_prev {k : ℕ} {x : ℤ} (h : Forced P m (k+1) x) : Forced P m k x := by
  rw [Forced] at h
  obtain ⟨a,b,ha,hb,ha',_,hb',_⟩ := h
  exact forced_interval P m k ha hb ha' hb'

theorem forced_anti {k l : ℕ} {x : ℤ} (hle : l ≤ k) (h : Forced P m k x) :
    Forced P m l x := by
  induction k generalizing l with
  | zero =>
    have he : l=0 := by omega
    rw [he]
    exact trivial
  | succ k ih =>
    by_cases he : l = k+1
    · exact he.symm ▸ h
    · exact ih (by omega) (forced_prev P m h)

theorem barrier_or_gap :
    (∃ x, Forced P m m x) ∨
    (∃ g : ℤ → ℕ, Valley g ∧ (∀ x, g x < m) ∧ ∀ x, ¬ P (g x) x) := by
  classical
  by_cases hb : ∃ x, Forced P m m x
  · exact Or.inl hb
  right
  let pool (x : ℤ) := (range (m+1)).filter (fun k => Forced P m k x)
  have ne (x : ℤ) : (pool x).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),trivial⟩⟩
  let r (x : ℤ) := (pool x).max' (ne x)
  have hm (x : ℤ) : r x < m ∧ Forced P m (r x) x := by
    have h : r x ∈ pool x := max'_mem _ (ne x)
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    have := mem_range.mp h₀
    have hr : r x ≠ m := fun eq => hb ⟨x,eq ▸ h₁⟩
    exact ⟨by omega,h₁⟩
  have up (x : ℤ) (k : ℕ) (h : k ≤ m) (hx : Forced P m k x) : k ≤ r x := by
    exact le_max' (pool x) k (mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩)
  refine ⟨fun x => m-1-r x,?_,?_,?_⟩
  · intro x y z hxy hyz
    let k := min (r x) (r z)
    have ha := forced_anti P m (show k ≤ r x from min_le_left _ _) (hm x).2
    have hc := forced_anti P m (show k ≤ r z from min_le_right _ _) (hm z).2
    have hy := forced_interval P m k hxy hyz ha hc
    have hx' := (hm x).1
    have hle := up y k (by unfold k; omega) hy
    dsimp only
    unfold k at hle
    omega
  · intro x
    have := (hm x).1
    dsimp only
    omega
  · intro x hx
    have hr := hm x
    have he : Forced P m (r x+1) x := by
      rw [Forced]
      exact ⟨x,x,le_rfl,le_rfl,hr.2,hx,hr.2,hx⟩
    have := up x (r x+1) (by omega) he
    omega

theorem forced_game {k : ℕ} {x : ℤ} (h : Forced P m k x) (sign : ℕ → Bool) (hk : k ≤ m) :
    ∃ f : ℕ → ℤ, f (m-k) = x ∧
      ∀ j : ℕ, m-k ≤ j → j < m → P j (f (j+1)) ∧
        (if sign j then f j ≤ f (j+1) else f (j+1) ≤ f j) := by
  induction k generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,?_⟩
    intro j ha hb
    omega
  | succ k ih =>
    let i := m-(k+1)
    rw [Forced] at h
    obtain ⟨a,b,ha,hb,hfa,pa,hfb,pb⟩ := h
    have he : m-1-k=i := by unfold i; omega
    rw [he] at pa pb
    have aux : ∃ y, Forced P m k y ∧ P i y ∧ (if sign i then x ≤ y else y ≤ x) := by
      split
      · exact ⟨b,hfb,pb,hb⟩
      · exact ⟨a,hfa,pa,ha⟩
    obtain ⟨y,hy,py,hs⟩ := aux
    obtain ⟨f,hf,hr⟩ := ih hy (by omega)
    let g (j : ℕ) := if j = i then x else f j
    have gi : g i = x := by simp [g]
    have gi' : g (i+1) = y := by
      have hh : i+1=m-k := by unfold i; omega
      simp only [g, Nat.succ_ne_self, ↓reduceIte]
      rw [hh]
      exact hf
    refine ⟨g,gi,?_⟩
    intro j hl hj
    change i ≤ j at hl
    by_cases eq : j = i
    · rw [eq,gi,gi']
      exact ⟨py,hs⟩
    · have gj : g j = f j := if_neg eq
      have gj' : g (j+1) = f (j+1) := if_neg (by omega)
      rw [gj,gj']
      exact hr j (by unfold i at *; omega) hj

end Barrier


section Contacts

variable {ι κ : Type} (s : Finset ι) (t : Finset κ)
    {n : ℕ} {L : ι → ℤ → ℤ → Prop} {R : κ → ℤ → ℤ → Prop}

def Occ (s : Finset ι) (L : ι → ℤ → ℤ → Prop) (a b : ℕ) (neg : Bool) (j : ℕ) (x : ℤ) :=
  ∃ i ∈ s, sample a b neg (L i) j x

theorem contact_interval
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a m : ℕ} (ha : a + t.card + 1 = n) (hm : 2*m ≤ a+2) (neg : Bool) :
    ∃ x, Forced (Occ s L a t.card neg) m m x := by
  rcases barrier_or_gap (Occ s L a t.card neg) m with h|⟨g,hg,hgm,hgap⟩
  · exact h
  exfalso
  obtain ⟨f,hf,hsep⟩ := steep_selection hg (M:=m) (fun x => (hgm x).le)
  let u (j : ℕ) := rail a neg (g (f j))
  let v (j : ℕ) := scan t.card (f j)
  apply hits_dominate t hR (u:=u) (v:=v)
  · intro j hj
    have hdia : Diamond n (u j) (v j) := by
      have hq := hf (j:ℤ)
      have hm' := hgm (f j)
      unfold Diamond u v rail scan
      simp only [abs_eq_max_neg] at hq ⊢
      split <;> omega
    rcases hc _ _ hdia with ⟨i,hi,hw⟩ | h
    · exact (hgap _ ⟨i,hi,hw⟩).elim
    · exact h
  · intro i j hij
    have hdist := hsep (i:ℤ) (j:ℤ) (by omega)
    unfold u v rail scan
    rw [abs_lt] at hdist ⊢
    split <;> omega

theorem contact_choices
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a m : ℕ} (ha : a + t.card + 1 = n) (hm : 2*m ≤ a+2) (neg : Bool) :
    ∃ x, ∀ sign : ℕ → Bool, ∃ f : ℕ → ℤ, f 0 = x ∧
      ∀ j : ℕ, j < m → Occ s L a t.card neg j (f (j+1)) ∧
        (if sign j then f j ≤ f (j+1) else f (j+1) ≤ f j) := by
  obtain ⟨x,hx⟩ := contact_interval s t hR hc ha hm neg
  refine ⟨x,fun sign => ?_⟩
  obtain ⟨f,hf,hg⟩ := forced_game _ _ hx sign le_rfl
  rw [Nat.sub_self] at hf hg
  exact ⟨f,hf,fun j hj => hg j (Nat.zero_le _) hj⟩

def DoubleVisit (a b m : ℕ) (neg inc : Bool) (F : ℤ → ℤ → Prop) : Prop :=
  ∃ j k : ℕ, j < k ∧ k < m ∧ ∃ x y : ℤ, sample a b neg F j x ∧
    sample a b neg F k y ∧ (if inc then x < y else y < x)

theorem contact_repeat [Nonempty ι]
    (hL : ∀ i ∈ s, AffineTrace (L i)) (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a m : ℕ} (ha : a + t.card + 1 = n) (hm : 2*m ≤ a+2) (neg inc : Bool)
    (hbad : (wing s L a t.card neg m).card < m) :
    ∃ i ∈ s, DoubleVisit a t.card m neg inc (L i) := by
  classical
  obtain ⟨_,choices⟩ := contact_choices s t hR hc ha hm neg
  obtain ⟨f,_,hits⟩ := choices (fun _ => inc)
  have next (j : ℕ) (hj : j < m) := (hits j hj).2
  have sorted (j k : ℕ) (hjk : j ≤ k) (hkm : k ≤ m) :
      if inc then f j ≤ f k else f k ≤ f j := by
    induction k with
    | zero =>
      have he : j = 0 := by omega
      rw [he]
      split <;> exact le_rfl
    | succ k ih =>
      by_cases he : j = k+1
      · rw [he]
        split <;> exact le_rfl
      · have h₁ := ih (by omega) (by omega)
        have h₂ := next k (by omega)
        cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢ <;> omega
  have aux (j : ℕ) : ∃ i : ι, j < m → i ∈ s ∧ sample a t.card neg (L i) j (f (j+1)) := by
    by_cases hj : j < m
    · obtain ⟨i,hi,hp⟩ := (hits j hj).1
      exact ⟨i,fun _ => ⟨hi,hp⟩⟩
    · exact ⟨Classical.arbitrary _,fun h => (hj h).elim⟩
  choose e he using aux
  have hmap : Set.MapsTo e ↑(range m) ↑(wing s L a t.card neg m) := by
    intro j hj
    have h := mem_range.mp hj
    exact (mem_reach _ _).mpr ⟨(he j h).1,j,Nat.zero_le _,h,_,(he j h).2⟩
  obtain ⟨j,hj,k,hk,hne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range m) (t:=wing s L a t.card neg m) (by simpa using hbad) hmap
  have hpair (p q : ℕ) (hpq : p < q) (hq : q < m) (hp : e p = e q) :
      ∃ i ∈ s, DoubleVisit a t.card m neg inc (L i) := by
    obtain ⟨hi,hw⟩ := he p (by omega)
    have hw' := (he q hq).2
    rw [← hp] at hw'
    have hle := aff_lip (hL _ hi) hw hw'
    have hs := sorted (p+1) (q+1) (by omega) (by omega)
    refine ⟨e p,hi,p,q,hpq,hq,_,_,hw,hw',?_⟩
    unfold rail scan at hle
    simp only [abs_eq_max_neg] at hle
    cases neg <;> cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hs ⊢ <;> omega
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact hpair j k hlt (mem_range.mp hk) eq
  · exact hpair k j hgt (mem_range.mp hj) eq.symm

end Contacts


theorem slope_order {c d x y : ℤ} (h : |c*x+d*y| < 2*|c|)
    (hx : 2 ≤ x) (hy : 0 ≤ y) :
    (c < 0 ∧ 0 < d) ∨ (0 < c ∧ d < 0) := by
  rw [abs_lt] at h
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc] at h
    have hh := mul_le_mul_of_nonneg_left hx hc
    have hd : d < 0 := by
      by_contra! hd
      have := mul_nonneg hd hy
      linarith
    exact Or.inr ⟨by omega,hd⟩
  · rw [abs_of_nonpos hc] at h
    have hh := mul_le_mul_of_nonpos_left hx hc
    have hd : 0 < d := by
      by_contra! hd
      have := mul_nonpos_of_nonpos_of_nonneg hd hy
      linarith
    exact Or.inl ⟨by omega,hd⟩

theorem visit_direction {a b m : ℕ} {neg inc : Bool} {F : ℤ → ℤ → Prop}
    {c d : ℤ} (hw : ∀ x y x' y', F x y → F x' y' →
      |c*(x-x') + d*(y-y')| < 2 * |c| ∧ (x+y-x'-y') % 2 = 0)
    (hd : DoubleVisit a b m neg inc F) :
    if neg = inc then (c < 0 ∧ 0 < d) ∨ (0 < c ∧ d < 0)
    else (c < 0 ∧ d < 0) ∨ (0 < c ∧ 0 < d) := by
  obtain ⟨j,k,hjk,_,x,y,w,w',hx⟩ := hd
  unfold sample at w w'
  cases neg
  · have hh := (hw _ _ _ _ w w').1
    have hx' : 2 ≤ rail a false j - rail a false k := by simp [rail]; omega
    cases inc
    · exact slope_order hh hx' (by unfold scan; simp at hx; omega)
    · have hr : |c*(rail a false j - rail a false k) + (-d)*(scan b y-scan b x)| < 2*|c| := by
        rw [show (-d)*(scan b y-scan b x) = d*(scan b x-scan b y) by ring]
        exact hh
      have hh' := slope_order hr hx' (by unfold scan; simp at hx; omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · have hh := (hw _ _ _ _ w' w).1
    have hx' : 2 ≤ rail a true k - rail a true j := by simp [rail]; omega
    cases inc
    · have hr : |c*(rail a true k - rail a true j) + (-d)*(scan b x-scan b y)| < 2*|c| := by
        rw [show (-d)*(scan b x-scan b y) = d*(scan b y-scan b x) by ring]
        exact hh
      have hh' := slope_order hr hx' (by unfold scan; simp at hx; omega)
      simp only [Bool.true_eq_false, ↓reduceIte]
      omega
    · exact slope_order hh hx' (by unfold scan; simp at hx; omega)

theorem visits_disjoint {a b m : ℕ} {neg : Bool} {F : ℤ → ℤ → Prop}
    (h : AffineTrace F) (h₁ : DoubleVisit a b m neg true F)
    (h₂ : DoubleVisit a b m neg false F) : False := by
  obtain ⟨_,_,_,_,hw⟩ := h
  have ha := visit_direction hw h₁
  have hb := visit_direction hw h₂
  cases neg <;> simp at ha hb <;> omega

def TwoDrifts {ι : Type} (s : Finset ι) (L : ι → ℤ → ℤ → Prop) (a b m : ℕ)
    (neg : Bool) : Prop :=
  ∃ i ∈ s, ∃ k ∈ s, i ≠ k ∧ DoubleVisit a b m neg true (L i) ∧
    DoubleVisit a b m neg false (L k)

section TwoDriftsOrCommon

variable {ι κ : Type} [Nonempty ι] (s : Finset ι) (t : Finset κ)
    {n : ℕ} {L : ι → ℤ → ℤ → Prop} {R : κ → ℤ → ℤ → Prop}

theorem scarce_forces_both (hL : ∀ i ∈ s, AffineTrace (L i))
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a m : ℕ} (ha : a + t.card + 1 = n) (hm : 2*m ≤ a+2) (neg : Bool)
    (hbad : (wing s L a t.card neg m).card < m) :
    TwoDrifts s L a t.card m neg := by
  obtain ⟨i,hi,h₁⟩ := contact_repeat s t hL hR hc ha hm neg true hbad
  obtain ⟨k,hk,h₂⟩ := contact_repeat s t hL hR hc ha hm neg false hbad
  refine ⟨i,hi,k,hk,?_,h₁,h₂⟩
  intro eq
  subst k
  exact visits_disjoint (hL i hi) h₁ h₂

open Classical in
noncomputable def common (s : Finset ι) (L : ι → ℤ → ℤ → Prop) (a b p q : ℕ) :
    Finset ι := wing s L a b false p ∩ wing s L a b true q

def Pressure (s : Finset ι) (L : ι → ℤ → ℤ → Prop) (a b : ℕ) : Prop :=
  ∀ p q : ℕ, 2*p ≤ a+2 → 2*q ≤ a+2 →
    p+q ≤ s.card + (common s L a b p q).card ∨
    TwoDrifts s L a b p false ∨ TwoDrifts s L a b q true

theorem force_pressure (hL : ∀ i ∈ s, AffineTrace (L i))
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a : ℕ} (ha : a + t.card + 1 = n) :
    Pressure s L a t.card := by
  classical
  intro p q hp hq
  by_cases h₁ : (wing s L a t.card false p).card < p
  · exact Or.inr (Or.inl (scarce_forces_both s t hL hR hc ha hp false h₁))
  by_cases h₂ : (wing s L a t.card true q).card < q
  · exact Or.inr (Or.inr (scarce_forces_both s t hL hR hc ha hq true h₂))
  left
  have hsub : wing s L a t.card false p ∪ wing s L a t.card true q ⊆ s := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ((mem_reach _ _).mp h).1
    · exact ((mem_reach _ _).mp h).1
  have hle := card_le_card hsub
  have hcard := card_union_add_card_inter (wing s L a t.card false p) (wing s L a t.card true q)
  unfold common
  omega

end TwoDriftsOrCommon


def OnBothSides (n : ℕ) (s t : Family) : Prop :=
  Pressure s (Hit n) (n-1-t.card) t.card ∧ Pressure t (VHit n) (n-1-s.card) s.card

theorem necessary_pressure {n : ℕ} {s t F : Family}
    (hc : Covers n F) (he : s ∪ t = F) (hd : Disjoint s t) (h : Sublegal n s t)
    (hb : F.card < n-1) : OnBothSides n s t := by
  have hcard := card_union_of_disjoint hd
  rw [he] at hcard
  have hm := mixed_covers hc he
  constructor
  · exact force_pressure s t h.1 h.2 hm (by omega)
  · exact force_pressure t s h.2 h.1 (fun v u hv => (hm u v (diamond_flip hv)).symm)
      (n:=n) (by omega)

theorem common_or_turn {ι : Type} {s : Finset ι} {L : ι → ℤ → ℤ → Prop} {a b : ℕ}
    (h : Pressure s L a b) (hsize : s.card < a) :
    let m := (a+2)/2
    (2 + (1-a%2) ≤ (common s L a b m m).card) ∨
      TwoDrifts s L a b m false ∨ TwoDrifts s L a b m true := by
  intro m
  have hm : 2*m ≤ a+2 := by unfold m; omega
  rcases h m m hm hm with hc|hg
  · left
    unfold m at *
    omega
  · exact Or.inr hg

theorem smaller_scope : H2 ↔
    ∀ n : ℕ, 3 ≤ n → ∀ F : Family, Covers n F → Legal n F →
      ∀ s t : Family, s ∪ t = F → Disjoint s t → Sublegal n s t →
        BothWide n s t → OnBothSides n s t → n - 1 ≤ F.card := by
  rw [residual_scope]
  constructor
  · exact fun h n hn F hc hf s t he hd hs hw _ => h n hn F hc hf s t he hd hs hw
  · intro h n hn F hc hf s t he hd hs hw
    by_contra! hb
    exact (not_le_of_gt hb) (h n hn F hc hf s t he hd hs hw (necessary_pressure hc he hd hs hb))

end Chess

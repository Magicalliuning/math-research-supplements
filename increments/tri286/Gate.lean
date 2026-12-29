import RankAll

/-! External opportunities ignore the column itself. The test uses the
actual first-ray trajectory. A smaller value spent on an opportunity
can never be spent again in that column. -/
namespace Tri286.Gate
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag Tri286.Parity
open scoped Classical

def openAt (r : ℕ → ℕ) (c : ℤ) (n : ℕ) : Prop :=
  let x := ((n:ℤ)+c).toNat
  |c| ≤ n ∧ n ≤ r x ∧ ∀ i < x, r i ≠ n ∧ i+2*n ≠ x+2*r i

def hitBy (v : ℕ) (c : ℤ) (T : ℕ) :=
  ∃ n : ℕ, |c| ≤ n ∧ n ≤ T ∧ V n c=v

variable {r : ℕ → ℕ} {v : ℕ}

lemma label_eq (c : ℤ) (n : ℕ) (hc : |c| ≤ n) :
    let x := ((n:ℤ)+c).toNat
    x ≤ 2*n ∧ (x:ℤ)=n+c ∧ V n c=a (n*n+x) := by
  rw [abs_le] at hc
  let x := ((n:ℤ)+c).toNat
  have h : (x:ℤ)=n+c := by dsimp [x];omega
  refine ⟨by omega,h,?_⟩
  have eq : (n:ℤ)^2+n+c = ((n*n+x:ℕ):ℤ) := by push_cast;rw [pow_two];omega
  unfold V
  rw [eq,Int.toNat_natCast]

lemma usable (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (c : ℤ) (n : ℕ)
    (h : openAt r c n) (miss : ¬ hitBy v c n) : V n c < v := by
  obtain ⟨hc,hn,hblock⟩ := h
  obtain ⟨hx,hc',he⟩ := label_eq c n hc
  let x := ((n:ℤ)+c).toNat
  have hne : n ≠ r x := by
    intro e
    apply miss
    exact ⟨n,hc,le_rfl,he.trans (by simpa only [← e] using (hr x).2)⟩
  by_contra! high
  rw [he] at high
  obtain ⟨i,hi,hpos⟩ := earlier_Y r hr n x hx (lt_of_le_of_ne hn hne) high
  have hi' : i < x := by omega
  have hp := hblock i hi'
  rcases hpos with a|a|a
  · exact hp.1 a
  · have hit : (i:ℤ)-r i=c := by dsimp [x] at *;omega
    have hv := (hr i).1
    have hc'' : |c| ≤ (r i:ℤ) := by rw [abs_le];omega
    have hcell := (label_eq c (r i) hc'').2.2
    rw [show ((r i:ℤ)+c).toNat=i by omega] at hcell
    exact miss ⟨r i,hc'',by omega,hcell.trans (hr i).2⟩
  exact hp.2 a

lemma actual_open (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (c : ℤ) (n : ℕ)
    (hc : |c| ≤ n) (he : V n c=v) : openAt r c n := by
  obtain ⟨hx,_,hv⟩ := label_eq c n hc
  let x := ((n:ℤ)+c).toNat
  have e : r x=n := actual_left_injective (hr x).1 hx ((hr x).2.trans (he.symm.trans hv))
  refine ⟨hc,e.ge,fun i hi => ⟨?_,?_⟩⟩
  · intro h
    exact hi.ne (row_inj_Y r hr (h.trans e.symm))
  intro h
  exact hi.ne (projection_inj_Y r hr i x (Or.inr (by rw [e]; exact h)))

lemma column_unique (c : ℤ) (n m : ℕ) (hn : |c| ≤ n) (hm : |c| ≤ m)
    (h : V n c=V m c) : n=m := by
  obtain ⟨hx,he,hv⟩ := label_eq c n hn
  obtain ⟨hy,hf,hw⟩ := label_eq c m hm
  by_contra hne
  apply distinct_on_conflict hx hy hne _ (hv.symm.trans (h.trans hw))
  right;left;dsimp;omega

/-- Only v+1 opportunities are required, and they may be arbitrarily spaced. -/
theorem opportunity_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (T : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ T ∧ openAt r c n) (count : v < S.card) :
    hitBy v c T := by
  by_contra miss
  let f (n : ℕ) := V n c
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj h
    exact column_unique c i j (hs i hi).2.1 (hs j hj).2.1 h
  have sub : S.image f ⊆ range v := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    apply usable hr c i (hs i hi).2
    rintro ⟨n,hn,hni,e⟩
    exact miss ⟨n,hn,hni.trans (hs i hi).1,e⟩
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at b
  omega

/-- Tests only older cells, with no use of the proposed value at n. -/
def lowerBlocked (c : ℤ) (n v : ℕ) : Prop :=
  let i := ((n:ℤ)^2+n+c).toNat
  ∀ w < v, ∃ j < i, a j=w ∧ Conflict (cell i) (cell j)

/-- Exact finite criterion. The external gate ignores prior uses of v in
the column. A lower value may have been blocked on any of the four lines. -/
theorem hit_iff (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (T : ℕ) :
    hitBy v c T ↔ ∃ n ≤ T, openAt r c n ∧ lowerBlocked c n v := by
  constructor
  · rintro ⟨n,hc,hn,he⟩
    refine ⟨n,hn,actual_open hr c n hc he,fun w hw => ?_⟩
    unfold V at he
    exact previous_blocks (hw.trans_eq he.symm)
  rintro ⟨n,hn,h,low⟩
  by_contra miss
  have hlt := usable hr c n h (by
    rintro ⟨i,hi,hi',hv⟩
    exact miss ⟨i,hi,hi'.trans hn,hv⟩)
  obtain ⟨j,hj,he,hc⟩ := low (V n c) hlt
  apply greedy_allowed _ (cell j,a j) _ hc he
  exact (fill_entries _ _).mpr ⟨j,hj,rfl⟩

end Tri286.Gate

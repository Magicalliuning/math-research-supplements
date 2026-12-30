import Extraction

/-!
The angular model also works for every compact signed stack-balance
certificate. The comparison with the real walk uses boundary_count,
not an assumed rotor history for the certificate.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual Compass OMA.S_oeis_a402155
open RotorCycles (ZTable Balanced ZA injection)

def counts (k : ℤ) : Compass → ℤ
  | south => (k+3)/4
  | east => (k+2)/4
  | north => (k+1)/4
  | west => k/4

def digits (z : ZTable) (p : Pt) := (z p % 4).toNat

def covers (z : ZTable) (S : Finset Pt) :=
  ((0,1):Pt) ∈ S ∧ ∀ p, z p ≠ 0 → p ∈ S ∧ ∀ d, p+vect d ∈ S

lemma covering {n : ℕ} {z : ZTable} (hz : Balanced n z) : ∃ S, covers z S := by
  obtain ⟨A,h⟩ := hz.1
  let B := ({vect south,vect east,vect north,vect west}:Finset Pt)
  refine ⟨insert (0,1) (A ∪ (A ×ˢ B).image (fun b => b.1 + b.2)),mem_insert_self _ _,?_⟩
  intro p ne
  have m := h p ne
  refine ⟨mem_insert_of_mem (mem_union.mpr (Or.inl m)),fun d => ?_⟩
  apply mem_insert_of_mem
  exact mem_union.mpr (Or.inr (mem_image.mpr
    ⟨(p,vect d),mem_product.mpr ⟨m,by cases d <;> simp [B]⟩,rfl⟩))

def emitted (z : ZTable) (d : Compass) (p : Pt) : ℝ := counts (z p) d

def action (z : ZTable) (f : Pt → ℝ) (p : Pt) :=
  emitted z south p * (f p - f (p + vect south)) +
  emitted z east p * (f p - f (p + vect east)) +
  emitted z north p * (f p - f (p + vect north)) +
  emitted z west p * (f p - f (p + vect west))

variable {n : ℕ} {z : ZTable} {S : Finset Pt}

lemma array_shift (hs : covers z S) (d : Compass) (f : Pt → ℝ) :
    ∑ p ∈ S, emitted z d (p-vect d)*f p =
    ∑ p ∈ S, emitted z d p*f (p+vect d) := by
  apply translation
  intro p h
  have ne : z p ≠ 0 := by
    intro e
    cases d <;> norm_num [emitted,counts,e] at h
  exact ⟨(hs.2 _ ne).1,(hs.2 _ ne).2 d⟩

lemma array_div (hz : Balanced n z) (p : Pt) (hy : 1 ≤ p.2) :
    emitted z south p + emitted z east p + emitted z north p + emitted z west p =
    (if p=(0,1) then (n:ℝ) else 0) +
      (emitted z south (p-vect south) + emitted z east (p-vect east) +
       emitted z north (p-vect north) + emitted z west (p-vect west)) := by
  rcases p with ⟨x,y⟩
  have s : counts (z (x,y)) south + counts (z (x,y)) east +
      counts (z (x,y)) north + counts (z (x,y)) west = z (x,y) := by
    simp only [counts];omega
  have b : z (x,y) = (if (x,y)=(0,1) then (n:ℤ) else 0) +
      (counts (z (x,y+1)) south + counts (z (x-1,y)) east +
        counts (z (x,y-1)) north + counts (z (x+1,y)) west) := hz.2.2 x y hy
  simp only [emitted,vect,Prod.mk_sub_mk,sub_zero,sub_neg_eq_add]
  have t := congrArg (fun a : ℤ => (a:ℝ)) (s.trans b)
  push_cast at t
  split <;> rename_i h <;> simpa [h] using t

lemma array_test (hz : Balanced n z) (hs : covers z S) (m : ℤ) :
    ∑ p ∈ S, action z (kernel m) p = n * q m := by
  let f := kernel m
  have v (p : Pt) :
      emitted z south p * f p + emitted z east p * f p +
      emitted z north p * f p + emitted z west p * f p =
      (if p=(0,1) then (n:ℝ)*q m else 0) +
      (emitted z south (p-vect south)*f p + emitted z east (p-vect east)*f p +
       emitted z north (p-vect north)*f p + emitted z west (p-vect west)*f p) := by
    simp only [← add_mul]
    by_cases h : 1 ≤ p.2
    · rw [array_div hz p h,add_mul]
      split
      · rename_i e;rw [e,show f (0,1)=q m from kernel_source m]
      · rw [zero_mul]
    · have zero : f p = 0 := RotorLog.Ginf_zero (by change p.2 ≤ 0;omega)
      have miss : p ≠ (0,1) := by intro t;rw [t] at h;exact h le_rfl
      simp [miss,zero]
  have eq := sum_congr (show S=S from rfl) (fun p _ => v p)
  simp only [sum_add_distrib,array_shift hs,sum_ite_eq',if_pos hs.1] at eq
  change ∑ p ∈ S, action z f p = _
  simp only [action,mul_sub,sum_sub_distrib,sum_add_distrib]
  linarith only [eq]

lemma split_paid (a : ℤ) :
    (counts a south:ℝ) = ((a/4:ℤ):ℝ) + tag 1 (a%4).toNat ∧
    (counts a east:ℝ) = ((a/4:ℤ):ℝ) + tag 2 (a%4).toNat ∧
    (counts a north:ℝ) = ((a/4:ℤ):ℝ) + tag 3 (a%4).toNat := by
  simp only [counts,tag]
  constructor
  · split <;> norm_cast <;> omega
  constructor <;> split <;> norm_cast <;> omega

lemma array_local (hz : Balanced n z) (m : ℤ) (p : Pt) :
    action z (kernel m) p =
      (if p=(m,1) then ((z (m,1)/4:ℤ):ℝ) else 0) + part m (digits z p) p := by
  have lapEq :
      (kernel m p - kernel m (p + vect south)) + (kernel m p - kernel m (p + vect east)) +
      (kernel m p - kernel m (p + vect north)) + (kernel m p - kernel m (p + vect west)) =
        RotorLog.lap (kernel m) p := by
    rcases p with ⟨x,y⟩
    simp [RotorLog.lap,vect,Prod.mk_add_mk,sub_eq_add_neg]
    ring
  have t : ((z p / 4 : ℤ):ℝ) * RotorLog.lap (kernel m) p =
      (if p=(m,1) then ((z (m,1)/4:ℤ):ℝ) else 0) := by
    by_cases hp : 1 ≤ p.2
    · rw [kernel_lap m p hp]
      split
      · rename_i e;rw [e,mul_one]
      · rw [mul_zero]
    · have e : p ≠ (m,1) := by intro a; rw [a] at hp; exact hp le_rfl
      simp [hz.2.1 p (by omega),e]
  rw [← t,← lapEq]
  obtain ⟨a,b,c⟩ := split_paid (z p)
  have w : counts (z p) west = z p / 4 := rfl
  simp only [action,emitted,a,b,c,w,part,digits]
  ring

lemma array_discrepancy (hz : Balanced n z) (hs : covers z S) (m : ℤ) :
    (c n m:ℝ) - (n:ℝ)*q m = tag 1 (digits z (m,1)) -
      ∑ p ∈ S, part m (digits z p) p := by
  have eq := array_test hz hs m
  simp only [array_local hz,sum_add_distrib,sum_ite_eq'] at eq
  have g : (if (m,1) ∈ S then ((z (m,1)/4:ℤ):ℝ) else 0) = ((z (m,1)/4:ℤ):ℝ) := by
    split
    · rfl
    · rename_i no
      have zero : z (m,1) = 0 := by by_contra ne; exact no (hs.2 _ ne).1
      norm_num [zero]
  rw [g] at eq
  have v := (split_paid (z (m,1))).1
  have t : counts (z (m,1)) south = (c n m:ℤ) := RotorCycles.boundary_count hz m
  rw [t,Int.cast_natCast] at v
  unfold digits
  unfold digits at eq
  linarith only [v,eq]

def staticMode (d : Pt → ℕ) (m : ℤ) := ∑ᶠ p : Pt, angular m (d p) p

theorem certificate_error (hz : Balanced n z) (m : ℤ) :
    |(c n m:ℝ) - n*q m + staticMode (digits z) m| ≤ 12500421 := by
  obtain ⟨S,hs⟩ := covering hz
  let A := S.filter (fun p => 1 ≤ p.2)
  have inS : staticMode (digits z) m = ∑ p ∈ S, angular m (digits z p) p := by
    apply finsum_eq_sum_of_support_subset
    intro p h
    by_contra no
    have t : z p = 0 := by by_contra ne;exact no (hs.2 _ ne).1
    apply h
    change angular m (digits z p) p = 0
    rw [show digits z p = 0 by simp [digits,t]]
    exact (empty_phase m p).1
  have eq : ∑ p ∈ A, |remAt m (digits z p) p| =
      ∑ p ∈ S, |remAt m (digits z p) p| := by
    apply sum_subset (filter_subset _ _)
    intro p hp no
    have ne : ¬1 ≤ p.2 := fun a => no (mem_filter.mpr ⟨hp,a⟩)
    rw [show digits z p = 0 by simp [digits,hz.2.1 p (by omega)],(empty_phase m p).2.2,abs_zero]
  have a := summable_error m (digits z) A (fun _ hp => (mem_filter.mp hp).2)
  rw [eq] at a
  have upper := (abs_sum_le_sum_abs (fun p => remAt m (digits z p) p) S).trans a
  rw [array_discrepancy hz hs m,inS,show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros;ring,
    ← sum_sub_distrib]
  have t : |tag 1 (digits z (m,1))| ≤ 1 := by unfold tag; split <;> norm_num
  exact (abs_sub _ _).trans ((add_le_add t upper).trans (by norm_num))

theorem digit_error {H : ℕ} {d : RotorCycles.ZTable} (h : RotorCycles.Decode n H d) (m : ℤ) :
    |(c n m:ℝ) - n*q m + staticMode (fun p => (d p).toNat) m| ≤ 12500421 := by
  have eq : digits (RotorCycles.guess H d) = fun p => (d p).toNat := by
    funext p
    have := h.1.1 p
    simp only [digits,RotorCycles.guess]
    omega
  rw [← eq]
  exact certificate_error (RotorCycles.decode_balanced h) m

end RotorMode
end
#print axioms RotorMode.array_discrepancy
#print axioms RotorMode.certificate_error
#print axioms RotorMode.digit_error

import Offset

/-! The three streams at a cut. Each stream is compared to the same
one at zero, with its own shift. -/
namespace Tri286.Offset
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def src (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if x+J < r x+C then 1 else 0
noncomputable def mid (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0
noncomputable def far (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0

lemma src_le (r : ℕ → ℕ) (J C x : ℕ) : src r J C x ≤ 1 := by unfold src;split <;> omega
lemma mid_le (r : ℕ → ℕ) (J C x : ℕ) : mid r J C x ≤ 1 := by unfold mid;split <;> omega
lemma far_le (r : ℕ → ℕ) (J C x : ℕ) : far r J C x ≤ 1 := by unfold far;split <;> omega

lemma image_sum (U : ℕ → Prop) [DecidablePred U] (g : ℕ → ℕ)
    (hg : ∀ i, U i → i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ)
    (h : ℕ → ℤ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i=t then h t else 0)) =
      ∑ i ∈ range n, (if U i ∧ g i<n then h (g i) else 0) := by
  rw [← sum_filter,← sum_filter]
  let S := (range n).filter (fun i => U i ∧ g i<n)
  have eq : (range n).filter (fun t => ∃ i, U i ∧ g i=t)=S.image g := by
    ext t
    constructor
    · intro ht
      obtain ⟨hn,i,hi,rfl⟩ := mem_filter.mp ht
      have := mem_range.mp hn
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ((hg i hi).trans_lt this),hi,this⟩,rfl⟩
    intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hu,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hn,i,hu,rfl⟩
  rw [eq,sum_image (gi.mono (show ↑S ⊆ {i | U i} from fun i hi => (mem_filter.mp hi).2.1))]

variable {v : ℕ} {r : ℕ → ℕ}

lemma at_center (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (n : ℕ) :
    count (mid r 0 0) n + 2*count (far r 0 0) n = tilt r n+n := by
  let U (i : ℕ) := i < r i
  let f (i : ℕ) := 2*r i-i
  have hi : Function.Injective f := by
    intro i j e
    have := (hr i).1
    have := (hr j).1
    exact projection_inj_Y r hr i j (Or.inr (by dsimp [f] at e;omega))
  have mid0 (t : ℕ) : (mid r 0 0 t:ℤ) = if ∃ i, U i ∧ r i=t then 1 else 0 := by
    simp [mid,U]
  have far0 (t : ℕ) : (far r 0 0 t:ℤ) = if ∃ i, U i ∧ f i=t then 1 else 0 := by
    have e : (∃ i, U i ∧ 2*r i=t+i) ↔ ∃ i, U i ∧ f i=t := by
      dsimp [U,f]; constructor <;> rintro ⟨i,h,e⟩ <;> exact ⟨i,h,by omega⟩
    simp only [far,add_zero,mul_zero,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    exact if_congr e rfl rfl
  have m := image_sum U r (fun i h => (show i < r i from h).le)
    (row_inj_Y r hr).injOn n (fun _ => 1)
  have b := image_sum U f (fun i h => by dsimp [U] at h; dsimp [f];omega)
    hi.injOn n (fun _ => 1)
  unfold count tilt
  simp only [mid0,far0,sub_add_cancel]
  rw [m,b,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [U,rate,f]
  split_ifs <;> omega

lemma cone_identity (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C n : ℕ) :
    flux r J C n = cone (src r J C) n - cone (mid r J C) n - cone (far r J C) n := by
  let U (i : ℕ) := i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := i+d i
  let w (i : ℕ) := i+2*d i
  have gi : Set.InjOn g {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [g,d] at he
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn w {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [w,d] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  let h (t : ℕ) : ℤ := ((n-t:ℕ):ℤ)
  have e (t : ℕ) : (mid r J C t:ℤ)*h t = if ∃ i, U i ∧ g i=t then h t else 0 := by
    have eq : (∃ i, i+J < r i+C ∧ r i+C=t+J) ↔ ∃ i, U i ∧ g i=t := by
      dsimp [U,g,d];constructor <;> rintro ⟨i,a,b⟩ <;> exact ⟨i,a,by omega⟩
    simp only [mid,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
    exact if_congr eq rfl rfl
  have e' (t : ℕ) : (far r J C t:ℤ)*h t = if ∃ i, U i ∧ w i=t then h t else 0 := by
    have eq : (∃ i, i+J < r i+C ∧ 2*(r i+C)=t+2*J+i) ↔ ∃ i, U i ∧ w i=t := by
      dsimp [U,w,d];constructor <;> rintro ⟨i,a,b⟩ <;> exact ⟨i,a,by omega⟩
    simp only [far,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
    exact if_congr eq rfl rfl
  have em : cone (mid r J C) n = ∑ i ∈ range n, (if U i ∧ g i<n then h (g i) else 0) :=
    (sum_congr rfl (fun t _ => e t)).trans (image_sum U g (by intro i _;dsimp [g];omega) gi n h)
  have ef : cone (far r J C) n = ∑ i ∈ range n, (if U i ∧ w i<n then h (w i) else 0) :=
    (sum_congr rfl (fun t _ => e' t)).trans (image_sum U w (by intro i _;dsimp [w];omega) wi n h)
  rw [em,ef,cone,← sum_sub_distrib,← sum_sub_distrib,flux]
  apply sum_congr rfl
  intro i _
  simp only [U,g,w,d,term,src,h,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega

lemma align (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ H, ∀ t ≥ H, src r J C t=src r 0 0 t ∧
       mid r J C (t+C)=mid r 0 0 (t+J) ∧
       far r J C (t+2*C)=far r 0 0 (t+2*J) := by
  obtain ⟨A,hA⟩ := narrow_band_Y r hr J 0 (J+1)
  obtain ⟨B,hB⟩ := narrow_band_Y r hr 0 0 C
  have agree (i : ℕ) (h : A+B < r i) : i+J < r i+C ↔ i < r i := by
    constructor
    · intro e
      by_contra! hn
      have := hB i (by omega) (by omega)
      omega
    intro e
    by_contra! hn
    have := hA i (by omega) (by omega)
    omega
  refine ⟨2*(A+B)+1,fun t ht => ?_⟩
  simp only [src,mid,far,mul_zero,add_zero]
  refine ⟨if_congr (agree t (by have := (hr t).1;omega)) rfl rfl,?_,?_⟩
  · apply if_congr _ rfl rfl
    constructor <;> rintro ⟨i,hi,e⟩
    · exact ⟨i,(agree i (by omega)).mp hi,by omega⟩
    exact ⟨i,(agree i (by omega)).mpr hi,by omega⟩
  apply if_congr _ rfl rfl
  constructor <;> rintro ⟨i,hi,e⟩
  · exact ⟨i,(agree i (by omega)).mp hi,by omega⟩
  exact ⟨i,(agree i (by omega)).mpr hi,by omega⟩

end Tri286.Offset

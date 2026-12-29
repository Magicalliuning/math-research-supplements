import Powers
/-!
# Many distinct actual values on every odd projection scale

Liuning Peng (Magicalliuning), with OpenAI Codex.
The periodic-orbit counting idea is due to @Ho2ru, parent board
2663211 and 2663323. This proof gives an explicit polynomial loss using
the Lean family theorem instead of a normality estimate.
-/
open OMA.S_oeis_a303462 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def values (x : ℕ) := x=0 ∨ InImage x
def levels (n : ℕ) := (Finset.range (10^n)).filter values

variable {q : ℕ}

def orbit (f : ZMod q → Fin 10) (g : ℕ → ℕ) :=
  ∃ a b : ZMod q, Function.Surjective (fun y : ZMod q => a*y+b) ∧
    ∀ j : ℕ, g j = (f (a*j+b)).val

theorem orbit_rays (odd : Odd q) (f : ZMod q → Fin 10) : Rays (orbit f) := by
  have unit : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr odd)
  obtain ⟨c,hc⟩ : ∃ c : ZMod q, c*2=1 := by
    obtain ⟨u,hu⟩ := unit
    exact ⟨↑(u⁻¹),by rw [←hu];simp⟩
  constructor
  · exact ⟨fun j => (f (j:ZMod q)).val,1,0,fun y => ⟨y,by simp⟩,by simp⟩
  · rintro g ⟨a,b,_,e⟩ j
    rw [e];exact Fin.isLt _
  · rintro g ⟨a,b,sur,e⟩ t
    refine ⟨a,a*t+b,?_,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := sur x
      exact ⟨y-t,by rw [←hy];ring⟩
    intro j
    dsimp only
    rw [e,Nat.cast_add];congr 2;ring
  · rintro g ⟨a,b,sur,e⟩
    let h (j : ℕ) := (f ((a*c)*j+(b-a*c))).val
    refine ⟨h,⟨a*c,b-a*c,?_,fun _ => rfl⟩,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := sur x
      refine ⟨2*y+1,?_⟩
      rw [←hy]
      linear_combination a*y*hc
    · intro j
      rw [e]
      unfold h
      push_cast
      have z : a*c*(2*(j : ZMod q)+1)+(b-a*c)=a*j+b := by linear_combination a*(j : ZMod q)*hc
      rw [z]

/-- Recover both input words from an actual term, two affine parameters,
the offset (one or two digits) and one missing initial digit. -/
theorem code_exists (hq : 2 ≤ q) (odd : Odd q)
    (f : ZMod q → Fin 10) (g : Fin (q-1) → Fin 10) :
    ∃ x ∈ levels (2*q), ∃ o : Fin 3, ∃ a b : ZMod q, ∃ d : Fin 10,
      Function.Surjective (fun y : ZMod q => a*y+b) ∧ f b = d ∧
      ∀ j : Fin (q-1),
        (word x).getD (o.val+2*j.val) 0 = (g j).val ∧
        (word x).getD (o.val+(2*j.val+1)) 0 = (f (a*(↑j.val+1)+b)).val := by
  obtain ⟨K,hK⟩ := wide (2*q+5)
  obtain ⟨k,hk,h,⟨a,b,sur,e⟩,matchh⟩ := projected (orbit_rays odd f) K q
  have bound := hK k hk
  let y := headAt k+1
  have left : cut k+1 < 2*y := by unfold y headAt;omega
  have right : 2*(y+(q-2))+1 < cut (k+1) := by rw [add];unfold y headAt;omega
  let free (j : ℕ) := if h : j/2 < q-1 then (g ⟨j/2,h⟩).val else 0
  have fd (j : ℕ) : free j < 10 := by
    unfold free
    split
    · exact Fin.isLt _
    · decide
  obtain ⟨i,_,o,sz,eo,hw⟩ := lift left right free fd
  have lo : o < 3 := by unfold y headAt at eo;omega
  refine ⟨OMA.S_oeis_a303462.a (i+1),?_,⟨o,lo⟩,a,b,f b,sur,rfl,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,Or.inr ⟨i,rfl⟩⟩
    apply (Nat.digits_length_le_iff (by decide) _).mp
    unfold W word at sz
    rw [List.length_reverse] at sz
    omega
  intro j
  change (W i).getD (o+2*j.val) 0 = _ ∧ (W i).getD (o+(2*j.val+1)) 0 = _
  rw [hw _ (by omega),hw _ (by omega),if_pos (by omega),if_neg (by omega)]
  constructor
  · simp [free,j.isLt]
  · rw [show y+(2*j.val+1)/2 = headAt k+(j.val+1) by unfold y;omega,
      matchh _ (by omega),e,Nat.cast_add,Nat.cast_one]

theorem size_bound (hq : 2 ≤ q) (odd : Odd q) :
    10^(2*q) ≤ 300*q^2*(levels (2*q)).card := by
  let _ : NeZero q := ⟨by omega⟩
  let Input := (ZMod q → Fin 10) × (Fin (q-1) → Fin 10)
  let Output := ↥(levels (2*q)) × Fin 3 × ZMod q × ZMod q × Fin 10
  have ex (v : Input) := code_exists hq odd v.1 v.2
  choose x hx o a b d he using ex
  let encode' : Input → Output := fun v => (⟨x v,hx v⟩,o v,a v,b v,d v)
  have inj : Function.Injective encode' := by
    intro v w eq
    have xe : x v = x w := congrArg (fun t : Output => t.1.val) eq
    have oe : o v = o w := congrArg (fun t : Output => t.2.1) eq
    have ae : a v = a w := congrArg (fun t : Output => t.2.2.1) eq
    have be : b v = b w := congrArg (fun t : Output => t.2.2.2.1) eq
    have de : d v = d w := congrArg (fun t : Output => t.2.2.2.2) eq
    obtain ⟨sur,fst,rest⟩ := he v
    simp only [xe,oe,ae,be,de] at fst rest sur
    obtain ⟨_,fst',rest'⟩ := he w
    apply Prod.ext
    · funext t
      obtain ⟨y,hy⟩ := sur t
      change a w*y+b w=t at hy
      rw [←hy]
      by_cases z : y.val = 0
      · have yz : y = 0 := by simpa only [z,Nat.cast_zero] using (ZMod.natCast_zmod_val y).symm
        rw [yz,mul_zero,zero_add,fst,fst']
      let j : Fin (q-1) := ⟨y.val-1,by have := y.val_lt;omega⟩
      have yj : (j.val : ZMod q)+1=y := by
        rw [←Nat.cast_succ,show j.val.succ=y.val by change (y.val-1).succ=y.val;omega,ZMod.natCast_zmod_val]
      have hh := (rest j).2.symm.trans (rest' j).2
      rw [yj] at hh
      exact Fin.ext hh
    · funext j
      exact Fin.ext ((rest j).1.symm.trans (rest' j).1)
  have card := Fintype.card_le_of_injective encode' inj
  simp only [Input,Output,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Fintype.card_coe] at card
  calc
    10^(2*q) = 10*(10^q * 10^(q-1)) := by
      rw [←pow_add,←pow_succ',show q+(q-1)+1=2*q by omega]
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left 10 card).trans
      exact le_of_eq (by ring)
end
end Suffix303
#print axioms Suffix303.size_bound

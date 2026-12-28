import CrossFine
import CrossSlope

namespace HalfRuns
namespace Cross

theorem xor_swap {a b c d : ℕ} (h : (a+c)%2=(b+d)%2) :
    (c+d)%2=(a+b)%2 := by
  have hh : ((c+d)%2+(a+b)%2)%2=0 := by
    rw [← Nat.add_mod,show c+d+(a+b)=a+c+(b+d) by omega,Nat.add_mod,h]
    omega
  omega

theorem slope_period {X Y t u s s' b c : ℕ} (ht : 3≤t) (hu : u≤2*t)
    (h : Law t X s b) (g : Law t Y s' c) :
    Uniform t u (fun i => (slope X b i+slope Y c i)%2) := by
  intro i hi
  exact xor_swap ((slope_law h ht (show i<2*t by omega)).trans
    (slope_law g ht (by omega)).symm)

theorem low_same {X Y t u s s' r r' : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hc : Nat.Coprime t u) (hx : X%27=9) (hy : Y%27=9)
    (hm : MirrorDigits (3*u+1) X) (hn : MirrorDigits (3*u+1) Y)
    (h : Law t X s 1) (g : Law u X r 1) (h' : Law t Y s' 1) (g' : Law u Y r' 1) :
    ∀ i≤t+u, bit X i=bit Y i := by
  have hz := flat (by omega) (by omega) hc (slope_period ht hr.le h h')
    (slope_period (by omega) (by omega) g g')
  have hl : slope X 1 0=0 := by have hh := (initial hx (le_refl 1)).1;omega
  have hl' : slope Y 1 0=0 := by have hh := (initial hy (le_refl 1)).1;omega
  intro i hi
  induction i with
  | zero => simp [bit];omega
  | succ i ih =>
    have hh := hz i (by omega)
    dsimp only at hh
    rw [hl,hl'] at hh
    have h1 : slope X 1 i=slope Y 1 i := by unfold slope at hh ⊢;omega
    unfold slope clean at h1
    rw [ih (by omega)] at h1
    have ha : bit X (i+1)≤1 := mirror_iff.mp hm _ (by omega)
    have hb : bit Y (i+1)≤1 := mirror_iff.mp hn _ (by omega)
    omega

theorem sign_eq {X Y t s s' : ℕ} (h : Law t X s 1) (h' : Law t Y s' 1)
    (hs : s≤1) (hs' : s'≤1) (h0 : bit X 0=bit Y 0) (ht : bit X t=bit Y t) : s=s' := by
  have hv := (h 0 (by omega)).trans (h' 0 (by omega)).symm
  rw [zero_add,h0,ht] at hv
  omega

theorem extend_eq {X Y t s : ℕ} (h : Law t X s 1) (h' : Law t Y s 1)
    (ht : 3≤t) (hm : MirrorDigits (3*t+1) X) (hn : MirrorDigits (3*t+1) Y)
    (he : ∀ i<t, bit X i=bit Y i) : ∀ i<3*t+1, bit X i=bit Y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hl : i<t
    · exact he i hl
    have hv := (h (i-t) (by omega)).trans (h' (i-t) (by omega)).symm
    rw [Nat.sub_add_cancel (by omega : t≤i),ih (i-t) (by omega) (by omega)] at hv
    have ha : bit X i≤1 := mirror_iff.mp hm _ hi
    have hb : bit Y i≤1 := mirror_iff.mp hn _ hi
    omega

theorem equal_mod {X Y k : ℕ} (he : ∀ i<k, bit X i=bit Y i) :
    X%3^k=Y%3^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [two_chunks X k 1,two_chunks Y k 1,ih (fun i hi => he i (by omega))]
    have hh : block X k 1=block Y k 1 := he k (by omega)
    rw [hh]

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.xor_swap
#print axioms HalfRuns.Cross.slope_period
#print axioms HalfRuns.Cross.low_same
#print axioms HalfRuns.Cross.sign_eq
#print axioms HalfRuns.Cross.extend_eq
#print axioms HalfRuns.Cross.equal_mod

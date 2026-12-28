import TernaryWindow

namespace HalfRuns
/-!
Proof-producing trit extension for three leading-zero padded residues.
Its finite applications use kernel reduction only.
-/
namespace Tree

def Eqns (β q s M u b d : ℕ) : Prop :=
  2*b^2+β*u ≡ 4*q*u*b+2*(β-1)*q^2*u^2 [MOD M] ∧
  8*d+s ≡ 12*b+4*(β-1)*q*u [MOD M]

def accept (β q s M u b d : ℕ) : Bool :=
  decide (u%3 ≠ 0 ∧
    (2*b^2+β*u)%M=(4*q*u*b+2*(β-1)*q^2*u^2)%M ∧
    (8*d+s)%M=(12*b+4*(β-1)*q*u)%M)

/-- Necessary if a lift terminates at exactly this prefix. -/
def EndOK (q M u : ℕ) : Prop :=
  2*q*u<M ∧ M≤3*q*u ∧ u ≠ 325 ∧ ¬ (q=27 ∧ M=81 ∧ u=1)

def terminal (q M u : ℕ) : Bool :=
  decide (2*q*u<M ∧ M≤3*q*u ∧ u ≠ 325 ∧ ¬ (q=27 ∧ M=81 ∧ u=1))

def next (M x : ℕ) (P : ℕ → Bool) : Bool := P x || P (x+M)

def alive (β q s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => true
  | k+1,M,u,b,d =>
    next M u fun U => next M b fun B => next M d fun D =>
      accept β q s (3*M) U B D &&
        (terminal q (3*M) U || alive β q s k (3*M) U B D)

def possible (β q s k : ℕ) : Bool := alive β q s k 1 0 0 0

theorem Eqns.reduce {β q s M u b d m q' : ℕ} (h : Eqns β q s M u b d)
    (hd : m ∣ M) (hq : q ≡ q' [MOD m]) : Eqns β q' s m (u%m) (b%m) (d%m) := by
  have hu : u%m ≡ u [MOD m] := Nat.mod_mod _ _
  have hb : b%m ≡ b [MOD m] := Nat.mod_mod _ _
  have he : d%m ≡ d [MOD m] := Nat.mod_mod _ _
  constructor
  · refine (((hb.pow 2).mul_left 2).add (hu.mul_left β)).trans
      ((h.1.of_dvd hd).trans ?_)
    exact ((((hq.mul_left 4).mul hu.symm).mul hb.symm).add
      (((hq.pow 2).mul_left (2*(β-1))).mul (hu.symm.pow 2)))
  · refine ((he.mul_left 8).add_right s).trans ((h.2.of_dvd hd).trans ?_)
    exact (hb.symm.mul_left 12).add ((hq.mul_left (4*(β-1))).mul hu.symm)

theorem bit {n z t : ℕ} (h : MirrorDigits n z) (ht : t<n) {P : ℕ → Bool}
    (hp : P (z%3^(t+1))=true) : next (3^t) (z%3^t) P=true := by
  rw [two_chunks z t 1] at hp
  have h1 := block_small (s:=t) (r:=1) h ht
  rw [pow_one] at h1
  unfold next
  rcases show block z t 1=0 ∨ block z t 1=1 by omega with he|he
  · rw [he,mul_zero,add_zero] at hp
    simp [hp]
  · rw [he,mul_one] at hp
    simp [hp]

theorem alive_of_digits {β q s r u b d : ℕ}
    (hu : MirrorDigits r u) (hb : MirrorDigits r b) (hd : MirrorDigits r d)
    (h3 : ¬ 3 ∣ u) (he : Eqns β q s (3^r) u b d) (hsmall : u<3^r)
    {k t : ℕ} (ht : t<r) (hend : r<t+k → EndOK q (3^r) u) :
    alive β q s k (3^t) (u%3^t) (b%3^t) (d%3^t)=true := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [alive]
    apply bit hu ht
    apply bit hb ht
    apply bit hd ht
    rw [← pow_succ']
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have hv := he.reduce (pow_dvd_pow 3 ht) (Nat.ModEq.refl q)
      have hw : u%3^(t+1)%3 ≠ 0 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : t+1 ≠ 0))]
        omega
      exact decide_eq_true ⟨hw,hv.1,hv.2⟩
    · apply Bool.or_eq_true_iff.mpr
      by_cases hk : r<t+1+k ∧ t+1=r
      · left
        rw [hk.2,Nat.mod_eq_of_lt hsmall]
        exact decide_eq_true (hend (by omega))
      · right
        by_cases h0 : k=0
        · subst k
          rfl
        exact ih (by omega) (fun h => hend (by omega))

theorem impossible {β q s r u b d k : ℕ} (ht : 0<r)
    (hu : MirrorDigits r u) (hb : MirrorDigits r b) (hd : MirrorDigits r d)
    (h3 : ¬ 3 ∣ u) (he : Eqns β q s (3^r) u b d) (hsmall : u<3^r)
    (hend : r<k → EndOK q (3^r) u) (hc : possible β q s k=false) : False := by
  have h := alive_of_digits (k:=k) hu hb hd h3 he hsmall ht (fun h => hend (by omega))
  rw [pow_zero,Nat.mod_one,Nat.mod_one,Nat.mod_one] at h
  exact Bool.noConfusion (hc.symm.trans h)

end Tree
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tree.Eqns.reduce
#print axioms HalfRuns.Tree.bit
#print axioms HalfRuns.Tree.alive_of_digits
#print axioms HalfRuns.Tree.impossible

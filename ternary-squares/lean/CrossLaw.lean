import CrossTrit

namespace HalfRuns
namespace Cross

def Law (t X s b : ℕ) : Prop := ∀ i : ℕ, i≤2*t →
  (bit X i+bit X (i+t)+s)%2=head b i+one (t+1) i

theorem law {t X s : ℕ} (ht : 3≤t) (hx : X%27=9)
    (hm : MirrorDigits (3*t+1) X) (hs : Small t X s) :
    ∃ b : ℕ, b≤1 ∧ Law t X s b := by
  obtain ⟨J,hj,he,hb,hd⟩ := shape ht hx hm hs
  have ha : X%3^t%27=9 := (Nat.mod_mod_of_dvd X (pow_dvd_pow 3 ht)).trans hx
  obtain ⟨b,hb1,_,_,hb'⟩ := model ha he hb
  have hmid : ∀ i : ℕ, i<t → (bit X (i+t)+bit J i+s)%2=0 := by
    intro i hi
    rw [add_comm i t,← block_bit (t:=t) hi]
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,hj⟩
    · omega
    · have h := complement_bit hj (Coupled.mirror_block hm (by omega)) hi
      omega
  have hw : ∀ i : ℕ, i<t →
      (bit X i+bit X (i+t)+s)%2=head b i ∧
      (bit X (i+t)+bit X (i+t+t)+s)%2=one 1 i := by
    intro i hi
    have h1 := hb' i
    rw [low_bit hi,block_bit hi,show t+t+i=i+t+t by omega] at h1
    have h2 := hmid i hi
    omega
  refine ⟨b,hb1,?_⟩
  intro i hi
  rcases lt_trichotomy i t with h|h|h
  · rw [show one (t+1) i=0 by unfold one;split<;>omega,add_zero]
    exact (hw i h).1
  · subst i
    rw [show head b t=0 by unfold head;split_ifs<;>omega,zero_add]
    simpa [one] using (hw 0 (by omega)).2
  rcases lt_or_eq_of_le hi with h'|h'
  · obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le h.le
    have hv := (hw j (by omega)).2
    rw [show j+t=i by omega] at hv
    rw [hv]
    unfold head one
    split_ifs <;> omega
  · have hw0 := hw 0 (by omega)
    have h0 : bit X 0=0 := by simp [bit];omega
    have ht' : bit X (t+t+t)+s=1 := by simpa [bit,block] using hd
    rw [h',two_mul]
    simp only [zero_add] at hw0
    have h2 := (mirror_iff.mp hm) (t+t) (by omega)
    have h1 := (mirror_iff.mp hm) t (by omega)
    change bit X (t+t)≤1 at h2
    change bit X t≤1 at h1
    have h3 : s≤1 := by omega
    have h4 : bit X (t+t)=1 := by
      simp [head,one,h0] at hw0
      interval_cases s <;> omega
    rw [h4,add_assoc,ht']
    unfold head one
    split_ifs <;> omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.law

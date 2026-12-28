import SignOrder
import SignSplit

namespace HalfRuns
namespace Grow

theorem free_add {m F D E R : ℕ} (hm : ¬2 ∣ m) (hd : m ∣ D)
    (he : ∀ k : ℕ, k ∣ D → k ∣ E → k ∣ 2)
    (hr : m ∣ R) (hf : F=R+E ∨ F+E=R) : m.Coprime F := by
  let k := m.gcd F
  have hk : k ∣ m := Nat.gcd_dvd_left _ _
  have hf' : k ∣ F := Nat.gcd_dvd_right _ _
  have hv : k ∣ R := hk.trans hr
  have hu : k ∣ E := by
    rcases hf with h|h
    · rw [h] at hf'
      exact (Nat.dvd_add_right hv).mp hf'
    · rw [← h] at hv
      exact (Nat.dvd_add_right hf').mp hv
  have h2 := he k (hk.trans hd) hu
  have hl := Nat.le_of_dvd (by decide : 0<2) h2
  change k=1
  by_contra! hn
  have hp : k≠0 := by rintro h;rw [h] at h2;exact (by decide : ¬0 ∣ 2) h2
  exact hm (by rwa [show 2=k by omega])

theorem signed_witness {H r s D E X F : ℕ} (h1 : H^51<r) (h2 : H^51<s)
    (hr : r ∣ H^105-1) (hs : s ∣ H^105+1)
    (h3 : r ∣ D) (h4 : s ∣ E) (h5 : r.Coprime s)
    (h6 : ¬2 ∣ r) (h7 : ¬2 ∣ s)
    (he : ∀ k : ℕ, k ∣ D → k ∣ E → k ∣ 2)
    (hf : F=(H^105-1)*X+E ∨ F+E=(H^105-1)*X)
    (hg : F=(H^105+1)*X+D ∨ F+D=(H^105+1)*X) :
    Witness H F r s := by
  have hu := free_add h6 h3 he (dvd_mul_of_dvd_left hr X) hf
  have hv := free_add h7 h4 (fun k h h' => he k h' h) (dvd_mul_of_dvd_left hs X) hg
  exact ⟨h1,h2,hr,hs,h5,hu.mul_left hv⟩

theorem signed_packet {h A B U V z w : ℕ} (hh : 3≤h)
    (sp : Split ((3^h)^2) A B) (hp : Seed (210*h) (U*A) (V*B))
    (hz : U*A+z=w) (hw : w+z=V*B) :
    ∀ F : ℕ, F=3^(105*h)*z+w ∨ F+w=3^(105*h)*z → SignedStrong h F := by
  obtain ⟨a,b,c,d,p⟩ := parts_exist hh sp
  let K := (3^h)^105
  have hk : 0<K := by dsimp [K];positivity
  have hK : K-1+1=K := by omega
  have h0 : K*z=(K-1)*z+z := by
    have he := congrArg (fun i => i*z) hK
    rwa [add_mul,one_mul,eq_comm] at he
  have ha : a ∣ A := ⟨c,p.ac⟩
  have hb : b ∣ B := ⟨d,p.bd⟩
  have hc : c ∣ A := ⟨a,p.ac.trans (mul_comm ..)⟩
  have hd : d ∣ B := ⟨b,p.bd.trans (mul_comm ..)⟩
  have hA : ¬2 ∣ A := by have := sp.a2;omega
  have hB : ¬2 ∣ B := by have := sp.b2;omega
  have hm : K-1=(3^h-1)*a*b := by have : (3^h-1)*a*b+1=K := p.minus;omega
  have hP : (3^h+1)*c*d=K+1 := p.plus
  have ha' : a ∣ K-1 := by rw [hm];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hb' : b ∣ K-1 := by rw [hm];exact dvd_mul_left _ _
  have hc' : c ∣ K+1 := by rw [← hP];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd' : d ∣ K+1 := by rw [← hP];exact dvd_mul_left _ _
  intro F hf
  rw [mul_comm 105 h,pow_mul] at hf
  change F=K*z+w ∨ F+w=K*z at hf
  have hq : (K+1)*z=K*z+z := by ring
  rcases hf with hf|hf
  · have h1 : F=(K-1)*z+V*B := by omega
    have h2 : F=(K+1)*z+U*A := by omega
    exact (signed_witness p.ap p.dp ha' hd' (dvd_mul_of_dvd_right ha U)
      (dvd_mul_of_dvd_right hd V) ((sp.ab.coprime_dvd_left ha).coprime_dvd_right hd)
      (fun h => hA (h.trans ha)) (fun h => hB (h.trans hd)) hp.common
      (Or.inl h1) (Or.inl h2)).strong (by omega)
  · have h1 : F+U*A=(K-1)*z := by omega
    have h2 : F+V*B=(K+1)*z := by omega
    exact (signed_witness p.bp p.cp hb' hc' (dvd_mul_of_dvd_right hb V)
      (dvd_mul_of_dvd_right hc U) ((sp.ab.symm.coprime_dvd_left hb).coprime_dvd_right hc)
      (fun h => hB (h.trans hb)) (fun h => hA (h.trans hc))
      (fun k h1 h2 => hp.common k h2 h1) (Or.inr h1) (Or.inr h2)).strong (by omega)

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.free_add
#print axioms HalfRuns.Grow.signed_witness
#print axioms HalfRuns.Grow.signed_packet

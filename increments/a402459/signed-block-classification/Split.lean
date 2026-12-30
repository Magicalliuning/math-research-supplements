import Carries

namespace TernaryGap

def Middle (t B V : ℕ) (D : ℤ) : Prop :=
  (D=(3:ℤ)^t-1 ∧ B=V) ∨ (D=(3:ℤ)^t+1 ∧ 2*(B+V)+1=3^t)

/-- A is the lowest block and C is the third. -/
def Profile (t A B C : ℕ) (D p : ℤ) : Prop :=
  (Diff t A C ∧ D ∣ 2*p^2-(1+(C:ℤ)-A) ∧
    ((D=(3:ℤ)^t-1 ∧ A+C=2*B+1) ∨ (D=(3:ℤ)^t+1 ∧ A+2*B+C=3^t))) ∨
  (D=(3:ℤ)^t+1 ∧ A=0 ∧
    ((C+2*B=(3:ℕ)^t+1 ∧ 2*p^2=2*((3:ℤ)^t)^2-((C:ℤ)+1)*3^t-1 ∧
      ∃ k<t, 0<k ∧ C=3^k+1) ∨
     (C=1 ∧ B=0 ∧ 2*p^2=((3:ℤ)^t)^2-2*3^t-1)))

theorem binomial {A V C T D p : ℤ} (he : A+C=2*V+1)
    (hf : Formula T A V 1 D p) :
    D∣2*p^2-(1+C-A) := by
  rcases hf with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨T+2-3*A+C,by linear_combination h-T*he⟩
  · exact ⟨3*A-C-2,by linear_combination h+T*he⟩

theorem last_eq {t B V C : ℕ} {D p : ℤ}
    (hv : Middle t B V D) (hd : D=(3:ℤ)^t+1)
    (hc : C+(3:ℕ)^t=2*V+2 ∨ C=2*V+2)
    (hf : Formula (3^t) 0 V 2 D p) :
    (C+2*B=(3:ℕ)^t+1 ∧ 2*p^2=2*((3:ℤ)^t)^2-((C:ℤ)+1)*3^t-1) ∨
    (C=1 ∧ B=0 ∧ 2*p^2=((3:ℤ)^t)^2-2*3^t-1) := by
  have ht : ((3:ℕ)^t:ℤ)=(3:ℤ)^t := by simp
  have hb : 2*(B+V)+1=3^t := by rcases hv with h|h <;> omega
  have hp := hf.resolve_left (by rintro ⟨h,_⟩;omega)
  rcases hc with hc|hc
  · have h1 : C=1 ∧ B=0 := by omega
    have h2 : 2*(V:ℤ)+1=(3:ℤ)^t := by omega
    exact .inr ⟨h1.1,h1.2,by linear_combination hp.2-(3:ℤ)^t*h2⟩
  · have h2 : (C:ℤ)=2*V+2 := by omega
    exact .inl ⟨by omega,by linear_combination hp.2+(3:ℤ)^t*h2⟩

theorem profile_of_carry {t A B V C : ℕ} {c z D p : ℤ}
    (ht : 0<t) (ha : Block t A) (hv : Block t V) (hc : Block t C)
    (h3 : 3∣A) (hm : Middle t B V D) (hp : |p|<(3:ℤ)^t)
    (hf : Formula (3^t) A V c D p)
    (he : c=(A:ℤ)+C-2*V+3^t*z) : Profile t A B C D p := by
  have hT := three_le ht
  have hto : (3:ℤ)^t%2=1 := by
    obtain ⟨r,hr⟩ := Side.even (D:=(3:ℤ)^t-1) (t:=t) (Or.inl rfl)
    omega
  have ht' : ((3:ℕ)^t:ℤ)=(3:ℤ)^t := by simp
  have ub (a : ℕ) (hh : Block t a) : 0≤(a:ℤ) ∧ 2*(a:ℤ)<3^t :=
    ⟨by omega,by exact_mod_cast hh.half⟩
  have hr := carry_range hT (ub A ha) (ub V hv) hp hf
  rcases possibilities hT hto (ub A ha) (ub V hv) (ub C hc) hr he with
    ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h1,_,h2⟩|⟨rfl,h⟩|⟨rfl,h1,h2⟩
  · have := ha.equal hv hc (by omega)
    exact (carry_zero hT (ub A ha) (by omega) hf).elim
  · refine .inl ⟨defect ha hv hc (by omega),binomial h hf,?_⟩
    rcases hm with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl ⟨h1,by omega⟩
    · exact .inr ⟨h1,by omega⟩
  · rw [h1] at hf
    exact (carry_wrap hT hp h2 hf).elim
  · obtain ⟨h1,h2,h4⟩ := carry_two ha hv hc h3 (by omega)
    obtain ⟨hd,za⟩ := carry_last hT hp (by omega) (by omega) (fun h => by
      have := h2 (by omega);omega) hf
    rw [za] at hf
    refine .inr ⟨hd,by omega,?_⟩
    rcases last_eq (C:=C) hm hd (.inr (by omega)) hf with hh|hh
    · exact .inl ⟨hh.1,hh.2,h4 (by omega)⟩
    · exact .inr hh
  · have h0 : A=0 := by omega
    obtain ⟨hd,za⟩ := carry_last hT hp (by omega) (by omega) (fun h => by omega) hf
    rw [za] at hf
    refine .inr ⟨hd,h0,?_⟩
    rcases last_eq (C:=C) hm hd (.inl (by omega)) hf with hh|hh
    · have hb : 2*(B+V)+1=3^t := by rcases hm with h|h <;> omega
      omega
    · exact .inr hh

end TernaryGap

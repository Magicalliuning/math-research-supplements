import GapApplication

namespace TernaryGap

/-- Fold an overlap of widths t and 2t+v to precision t at width v.
Multiplying by the conjugate T-s removes the smaller denominator. -/
theorem shorten {T R Y D E p q : ℤ} (ht : 3≤T)
    (hd : D=T-1 ∨ D=T+1) (he : E=R*T^2-1 ∨ E=R*T^2+1)
    (hp : |p|<T) (hq : |q|<R*T^2)
    (h1 : T^3 ∣ D*Y-p) (h2 : T^3 ∣ E*Y-q) :
    ∃ F a : ℤ, (F=R-1 ∨ F=R+1) ∧ |a|≤R ∧ T ∣ F*Y-a := by
  obtain ⟨G,hg,hg'⟩ : ∃ G : ℤ, G*D=T^2-1 ∧ |G|≤T+1 := by
    rcases hd with rfl|rfl
    · exact ⟨T+1,by ring,by rw [abs_le];omega⟩
    · exact ⟨T-1,by ring,by rw [abs_le];omega⟩
  obtain ⟨s,hsg,hs⟩ : ∃ s : ℤ, (s= -1 ∨ s=1) ∧ E=R*T^2+s := by
    rcases he with h|h
    · exact ⟨-1,Or.inl rfl,by omega⟩
    · exact ⟨1,Or.inr rfl,by omega⟩
  obtain ⟨j,hj⟩ := h1
  obtain ⟨l,hl⟩ := h2
  let a := (R+s)*Y-T*(l+s*G*j)
  have ha : T^2*a = q+s*(G*p) := by
    unfold a
    linear_combination hl + s*G*hj - s*Y*hg - Y*hs
  refine ⟨R+s,a,by omega,?_,⟨l+s*G*j,by unfold a;ring⟩⟩
  have hv := abs_add_le q (s*(G*p))
  rw [abs_mul,abs_mul,show |s|=1 by rcases hsg with rfl|rfl <;> norm_num,one_mul,← ha,
    abs_mul,abs_of_nonneg (sq_nonneg T)] at hv
  have hw := mul_le_mul hg' (show |p|≤T-1 by omega) (abs_nonneg _) (by omega)
  by_contra! hn
  linarith only [hv,hw,hq,mul_le_mul_of_nonneg_left (show R+1 ≤ |a| by omega) (sq_nonneg T)]

theorem seven {L x y t u : ℕ} {D E p q : ℤ} (ht : 0<t) (htu : t<u)
    (hl : 3*t+2≤L) (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean (3*t+2) (x^2))
    (hn : Near y t D p) (hm : Near y u E q) : 7*t ≤ 3*u+1 := by
  have htu' := separated ht htu hl hs hc hn hm
  let v := u-2*t
  have hv : 0<v := by omega
  have hu : (3:ℤ)^u=3^v*(3^t)^2 := by
    rw [← pow_mul,← pow_add,show v+t*2=u by omega]
  have he := hm.1
  unfold Side at he
  rw [hu] at he
  have hq := hm.2.1
  rw [hu] at hq
  have hh : ((3:ℤ)^t)^3 ∣ E*y-q :=
    dvd_trans (pow_dvd_pow_of_dvd (pow_dvd_pow _ htu.le) _) hm.2.2
  obtain ⟨F,a,hF,ha,hh'⟩ := shorten (three_le ht) hn.1 he hn.2.1 hq hn.2.2 hh
  have h3v : (3:ℤ) ∣ 3^v := dvd_pow_self _ hv.ne'
  have h3t : (3:ℤ) ∣ 3^t := dvd_pow_self _ ht.ne'
  have hfy := dvd_trans h3t hh'
  have hya : ¬ (3:ℤ) ∣ (y:ℤ) := by
    have hL : 3 ∣ 3^L := dvd_pow_self _ (by omega)
    have hx := bottom (by omega : 0<L) hs
    intro hyy
    have hy : 3 ∣ y := by omega
    have hy2 : 3 ∣ y^2 := dvd_pow hy (by decide)
    omega
  have ha' : |a| < (3:ℤ)^v := by
    have hny : ¬ (3:ℤ) ∣ F*y := by
      intro hy
      have hd3 := dvd_mul_of_dvd_left h3v (y:ℤ)
      rcases hF with rfl|rfl
      · rw [sub_mul,one_mul] at hy
        omega
      · rw [add_mul,one_mul] at hy
        omega
    by_contra! hh1
    have hae : |a|= (3:ℤ)^v := by omega
    rw [abs_eq_max_neg] at hae
    omega
  by_contra! hfail
  have hs' : 3*v+2 ≤ t := by omega
  apply no_lift (p:=a) (D:=F) hv (by omega : 3*v+2≤L) hs
    (fun i hi => hc i (by omega)) hF ha'
  apply dvd_trans _ hh'
  rw [← pow_mul,show (9:ℤ)=3^2 by norm_num,← pow_add]
  exact pow_dvd_pow _ (by omega)

/-- A general arithmetic gap failure returns the first forbidden digit. -/
theorem first_seven {L x y t u : ℕ} {D E p q : ℤ} (ht : 0<t) (htu : t<u)
    (hl : 3*t+2 ≤ L) (hs : 2*y^2+1=2*x^2+3^L) (hx : 2*x^2<3^L)
    (hn : Near y t D p) (hm : Near y u E q) (hu : 3*u+1 < 7*t) :
    ∃ i, 2 ≤ i ∧ i < 3*t+2 ∧ i+1 < L ∧ x^2/3^i%3=2 ∧ Clean i (x^2) := by
  classical
  have bad : ∃ i < 3*t+2, x^2/3^i%3>1 := by
    by_contra! hh
    exact (seven ht htu hl hs hh hn hm).not_gt hu
  let i := Nat.find bad
  have hi : i<3*t+2 ∧ x^2/3^i%3>1 := Nat.find_spec bad
  have he : x^2/3^i%3=2 := by omega
  have h9 := bottom (by omega : 0<L) hs
  have hlow : 2≤i := by
    by_contra! hh
    interval_cases i <;> norm_num at he <;> omega
  have htop : i+1<L := by
    by_contra! hh
    rw [show L=i+1 by omega,pow_succ (3:ℕ) i] at hx
    have := Nat.mod_add_div (x^2) (3^i)
    have htwo : 2 ≤ x^2 / 3^i := he.symm.le.trans (Nat.mod_le _ _)
    have := Nat.mul_le_mul_left (3^i) htwo
    omega
  refine ⟨i,hlow,hi.1,htop,he,?_⟩
  intro j hj
  have := Nat.find_min bad (show j<Nat.find bad from hj)
  omega

/-- Directly compare canonical digit words with the LTS shift operation. -/
theorem word_seven {w : List ℕ} {x y t u : ℕ} {D E p q : ℤ} (hb : ∀ d ∈ w, d ≤ 1)
    (hx : Nat.ofDigits 3 w = x^2) (hy : Nat.ofDigits 3 (w.map (· + 1)) = y^2)
    (ht : 0<t) (htu : t<u) (hl : 3*t+2≤w.length)
    (hn : Near y t D p) (hm : Near y u E q) : 7*t ≤ 3*u+1 := by
  have aux (v : List ℕ) (h : ∀ d ∈ v, d≤1) :
      Clean v.length (Nat.ofDigits 3 v) ∧
      2*Nat.ofDigits 3 (v.map (· + 1))+1=2*Nat.ofDigits 3 v+3^v.length := by
    induction v with
    | nil => simp [Clean,Nat.ofDigits]
    | cons d v ih =>
      obtain ⟨hd,he⟩ := ih (fun e he => h e (by simp [he]))
      have h0 := h d (by simp)
      rw [List.length_cons,List.map_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      constructor
      · intro i hi
        cases i with
        | zero =>
          simp only [pow_zero,Nat.div_one]
          omega
        | succ i =>
          rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
            Nat.div_eq_of_lt (by omega : d<3),zero_add]
          exact hd i (by omega)
      · omega
  have h := aux w hb
  rw [hx,hy] at h
  exact seven ht htu hl h.2 (fun i hi => h.1 i (by omega)) hn hm

end TernaryGap

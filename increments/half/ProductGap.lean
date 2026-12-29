import Separation

/-! Inverse arithmetic for nested realizations. The input and multiplier
are integer counts over powers of two. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join

private lemma sq_mod_two (a : ℤ) : a^2%2 = a%2 := by
  rw [sq,Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h|h <;> rw [h] <;> decide

private lemma peel {p q r : ℤ} (hp : p%2=1) (hq : q%2=1) (m : ℕ)
    (y z : ℤ) (hy : 0 < y) (hz : 0 < z) (hc : y < 2^m)
    (he : p*y^2 = 4*r*(2^m)^2 + q*z^2) :
    ∃ (d j : ℕ) (a b : ℤ), m = d+j ∧ y=2^d*a ∧ z=2^d*b ∧
      a%2=1 ∧ b%2=1 ∧ p*a^2 = 4*r*(2^j)^2 + q*b^2 := by
  induction m generalizing y z with
  | zero => rw [pow_zero] at hc; omega
  | succ m ih =>
    have hmod : p*y^2%2 = (4*r*(2^(m+1))^2 + q*z^2)%2 :=
      congrArg (fun u : ℤ => u%2) he
    rw [Int.add_emod,Int.mul_emod p,Int.mul_emod q,Int.mul_emod (4*r),Int.mul_emod 4,
      hp,hq,sq_mod_two y,sq_mod_two z] at hmod
    norm_num at hmod
    by_cases ho : y%2=1
    · exact ⟨0,m+1,y,z,by omega,by ring,by ring,ho,by omega,he⟩
    obtain ⟨a,ha⟩ := (show 2 ∣ y by omega)
    obtain ⟨b,hb⟩ := (show 2 ∣ z by omega)
    rw [ha,hb,pow_succ (2:ℤ) m] at he
    rw [pow_succ (2:ℤ) m] at hc
    have he' : p*a^2 = 4*r*(2^m)^2 + q*b^2 := by linarith only [he]
    obtain ⟨d,j,u,v,hm,hu,hv,h1,h2,h3⟩ := ih a b (by omega) (by omega) (by omega) he'
    exact ⟨d+1,j,u,v,by omega,by rw [ha,hu,pow_succ];ring,
      by rw [hb,hv,pow_succ];ring,h1,h2,h3⟩

/-- Common dyadic denominator 2^h. The split numerator is odd. -/
structure Profile (m : ℕ) (Y B : ℤ) (h : ℕ) (a b : ℤ) : Prop where
  point : Point (2^h) a b
  scale : ∃ d : ℕ, m = d+h ∧ Y = 2^d*(2*a) ∧ B = 2^d*b

theorem normalize {m : ℕ} {Y B : ℤ} (hy : 0 < Y) (hb : 0 < B) (hc : Y < 2^m)
    (he : 17*Y^2 = 16*(2^m)^2 + 4*B^2) :
    ∃ (h : ℕ) (a b : ℤ), Profile m Y B h a b := by
  have h2 : Y^2%2=0 := by omega
  rw [sq_mod_two] at h2
  obtain ⟨y,hy'⟩ := Int.dvd_of_emod_eq_zero h2
  rw [hy'] at he
  obtain ⟨d,h,a,b,hm,ha,hb',oa,ob,hn⟩ := peel (p:=17) (q:=1) (r:=1) (by decide)
    (by decide) m y B (by omega) hb (by omega) (by linarith only [he])
  have hd : 0 < (2:ℤ)^d := by positivity
  have pa : 0 < a := pos_of_mul_pos_right (by rw [← ha]; omega : 0 < (2:ℤ)^d*a) hd.le
  have pb : 0 < b := pos_of_mul_pos_right (by rw [← hb']; exact hb : 0 < (2:ℤ)^d*b) hd.le
  have eq : Y = 2^d*(2*a) := by rw [hy',ha];ring
  have ca : 2*a < 2^h := by
    rw [hm,pow_add,eq] at hc
    exact lt_of_mul_lt_mul_left hc hd.le
  have cb : 2*b < 2^h := by
    have hl := mul_self_lt_mul_self (by omega : 0 ≤ 2*a) ca
    by_contra! hab
    have hr := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ 2^h) hab
    linarith only [hl,hr,hn]
  exact ⟨h,a,b,⟨pa,pb,oa,ob,ca,cb,by linarith only [hn]⟩,d,hm,eq,hb'⟩

theorem multiplier_gap {h j : ℕ} {a b y z : ℤ}
    (hp : Point (2^h) a b) (oy : y%2=1) (oz : z%2=1)
    (hz : 0 < z) (hy : z ≤ y) (hc : y < 2^j)
    (he : 17*a^2*y^2 = 4*((2:ℤ)^h)^2*(2^j)^2 + b^2*z^2) :
    2*h+1 ≤ j ∧ z < y ∧ (2*((2:ℤ)^h)^2 ∣ y-z ∨ 2*((2:ℤ)^h)^2 ∣ y+z) := by
  have hn := hp.norm
  have key : 17*a^2*(y^2-z^2) = 4*((2:ℤ)^h)^2*((2^j)^2-z^2) := by
    linarith only [he,congrArg (fun t : ℤ => t*z^2) hn]
  have hodd : (17*a^2)%2 = 1 := by rw [Int.mul_emod,sq_mod_two,hp.oddA];decide
  have hv : 4*((2:ℤ)^h)^2 ∣ (y-z)*(y+z) := by
    have hh : 4*((2:ℤ)^h)^2 = 2^(h*2+2) := by rw [pow_add,pow_mul];ring
    rw [hh]
    apply remove_odd _ _ _ hodd
    rw [← hh]
    exact ⟨(2^j)^2-z^2, by linarith only [key]⟩
  have hstrict : z < y := by
    by_contra! hn'
    have hzy : y=z := by omega
    rw [hzy,sub_self,mul_zero] at key
    have hp' := mul_self_lt_mul_self (by omega : 0 ≤ z) (show z < 2^j by omega)
    have hs : 0 < 4*((2:ℤ)^h)^2*((2^j)^2-z^2) := by
      apply mul_pos (by positivity)
      linarith only [hp']
    exact hs.ne key
  have hw : 2*((2:ℤ)^h)^2 < 2*2^j := by
    rcases sign_choice h y z oy oz hv with hx|hx
    · have := Int.le_of_dvd (by omega : 0 < y-z) hx
      omega
    · have := Int.le_of_dvd (by omega : 0 < y+z) hx
      omega
  refine ⟨?_, hstrict, sign_choice h y z oy oz hv⟩
  by_contra! hn'
  have hle := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show j ≤ h*2 by omega)
  rw [pow_mul] at hle
  omega

#print axioms normalize
#print axioms multiplier_gap
end OMA.S_half_connected_spanning_subgraphs.Join

namespace OMA.S_half_connected_spanning_subgraphs.Join

private lemma lift_twice {h j : ℕ} {p q y v : ℤ}
    (_hu : 0 < (2:ℤ)^h) (huv : 4*q < ((2:ℤ)^h)^2) (hq : 0 < q)
    (hp : p = 4*((2:ℤ)^h)^2+q) (op : p%2=1)
    (hy : y < 2^j) (hv : -y ≤ v ∧ v < y) (ov : v%2=1)
    (hj : 2*h+1 ≤ j) (hd : 2*((2:ℤ)^h)^2 ∣ y-v)
    (he : p*y^2 = 4*((2:ℤ)^h)^2*(2^j)^2 + q*v^2) :
    4*h ≤ j+1 := by
  let U : ℤ := ((2:ℤ)^h)^2
  have hU : 0 < U := by unfold U; positivity
  change 4*q < U at huv
  change p = 4*U+q at hp
  change p*y^2 = 4*U*(2^j)^2 + q*v^2 at he
  have du : U ∣ (2:ℤ)^j := by
    unfold U
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨r,hr⟩ := du
  obtain ⟨d,hd⟩ := hd
  change y-v = 2*U*d at hd
  have dp : 0 < d := pos_of_mul_pos_right (by omega : 0 < 2*U*d) (by positivity)
  have dcap : U*d ≤ y := by linarith only [hv.1,hd]
  have hstep : p*U*d^2+p*d*v+v^2=U^2*r^2 := by
    apply mul_left_cancel₀ (show 4*U ≠ 0 by positivity)
    rw [show y = v+2*U*d by linarith only [hd],hp,hr] at he
    rw [hp]
    linarith only [he]
  have hdv : U ∣ v+p*d := by
    unfold U
    rw [← pow_mul]
    apply remove_odd _ _ _ ov
    rw [pow_mul]
    refine ⟨U*r^2-p*d^2,?_⟩
    change v * (v+p*d) = U * _
    linarith only [hstep]
  have heven : U % 2 = 0 := by
    have h0 : 0 < h := by
      by_contra! ha
      have h1 : h=0 := by omega
      unfold U at huv
      rw [h1,pow_zero,one_pow] at huv
      omega
    have h2 : 2 ∣ U := by
      unfold U
      rw [← pow_mul]
      exact dvd_pow_self _ (by omega)
    omega
  obtain ⟨w,hw⟩ := hdv
  have od : d%2=1 := by
    have hx := congrArg (fun x : ℤ => x%2) hw
    change (v+p*d)%2 = U*w%2 at hx
    rw [Int.add_emod,Int.mul_emod p,Int.mul_emod U,heven,op,ov] at hx
    norm_num at hx
    omega
  have hw' : U*w^2-p*d*w+p*d^2 = U*r^2 := by
    apply mul_left_cancel₀ hU.ne'
    rw [show v=U*w-p*d by linarith only [hw]] at hstep
    linarith only [hstep]
  have hw2 : U ∣ w-d := by
    unfold U
    rw [← pow_mul]
    have od' : (p*d)%2=1 := by rw [Int.mul_emod,op,od];decide
    apply remove_odd _ _ _ od'
    rw [pow_mul]
    refine ⟨w^2-r^2,?_⟩
    change p*d * (w-d) = U * _
    linarith only [hw']
  have hfinal : U^2 ∣ y+(U+q)*d := by
    obtain ⟨z,hz⟩ := hw2
    refine ⟨z,?_⟩
    rw [hp] at hw
    linarith only [hd,hw,congrArg (fun x : ℤ => U*x) hz]
  have hl := Int.le_of_dvd (show 0 < y+(U+q)*d by
    have : 0 < y := by omega
    positivity) hfinal
  have ht : U^2 < 4*2^j := by
    linarith only [hl,hy,dcap,mul_lt_mul_of_pos_right huv dp,mul_pos hU dp]
  have hlt : (2:ℤ)^(4*h) < 2^(j+2) := by
    rw [show 4*h=h*2*2 by omega,pow_mul,pow_mul,pow_add]
    change U^2 < 2^j * 2^2
    linarith only [ht]
  by_contra! hbad
  exact (not_lt_of_ge (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (show j+2 ≤ 4*h by omega))) hlt

end OMA.S_half_connected_spanning_subgraphs.Join

namespace OMA.S_half_connected_spanning_subgraphs.Join

theorem strong_multiplier_gap {h j : ℕ} {a b y z : ℤ}
    (hp : Point (2^h) a b) (oy : y%2=1) (oz : z%2=1)
    (hz : 0 < z) (hy : z ≤ y) (hc : y < 2^j)
    (he : 17*a^2*y^2 = 4*((2:ℤ)^h)^2*(2^j)^2 + b^2*z^2) :
    4*h ≤ j+1 := by
  obtain ⟨hj,hz',hw⟩ := multiplier_gap hp oy oz hz hy hc he
  have hbp : 0 < b^2 := pow_pos hp.posB _
  have hbc : 4*b^2 < ((2:ℤ)^h)^2 := by
    linarith only [mul_self_lt_mul_self (by linarith [hp.posB] : 0 ≤ 2*b) hp.capB]
  have hodd : (17*a^2)%2 = 1 := by rw [Int.mul_emod,sq_mod_two,hp.oddA];decide
  rcases hw with hm|hm
  · exact lift_twice (by positivity) hbc hbp hp.norm hodd hc (by omega) oz hj hm he
  · exact lift_twice (v:=-z) (by positivity) hbc hbp hp.norm hodd hc (by omega) (by omega)
      hj (by rw [sub_neg_eq_add]; exact hm) (by rw [neg_sq];exact he)

theorem profile_growth {m h n : ℕ} {Y B a b R S : ℤ}
    (base : Profile m Y B h a b)
    (hs : 0 < S) (hr : S ≤ R) (hc : R < 2^n)
    (he : 17*(Y*R)^2 = 16*(2^(m+n))^2+4*(B*S)^2) :
    ∃ (j : ℕ) (y z : ℤ), 4*h ≤ j+1 ∧ j ≤ n ∧
      Profile (m+n) (Y*R) (B*S) (h+j) (a*y) (b*z) := by
  have hp := base.point
  obtain ⟨d,hm,hY,hB⟩ := base.scale
  have eq : 17*a^2*R^2 = 4*((2:ℤ)^h)^2*(2^n)^2+b^2*S^2 := by
    apply mul_left_cancel₀ (show 4*((2:ℤ)^d)^2 ≠ 0 by positivity)
    rw [hm,pow_add,pow_add,hY,hB] at he
    linarith only [he]
  have op : (17*a^2)%2=1 := by rw [Int.mul_emod,sq_mod_two,hp.oddA];decide
  have oq : (b^2)%2=1 := by rw [sq_mod_two,hp.oddB]
  obtain ⟨e,j,y,z,hn,hy,hz,oy,oz,hnorm⟩ :=
    peel op oq n R S (by omega) hs hc eq
  have pe : 0 < (2:ℤ)^e := by positivity
  have pz := pos_of_mul_pos_right (hz ▸ hs : 0 < (2:ℤ)^e*z) pe.le
  have zy : z ≤ y := by
    rw [hz,hy] at hr
    exact le_of_mul_le_mul_left hr pe
  have cy : y < 2^j := by
    rw [hy,hn,pow_add] at hc
    exact lt_of_mul_lt_mul_left hc pe.le
  have py : 0 < y := by omega
  refine ⟨j,y,z,strong_multiplier_gap hp oy oz pz zy cy hnorm,by omega,?_,?_⟩
  · rw [pow_add]
    refine ⟨mul_pos hp.posA py,mul_pos hp.posB pz,?_,?_,?_,?_,?_⟩
    · rw [Int.mul_emod,hp.oddA,oy];decide
    · rw [Int.mul_emod,hp.oddB,oz];decide
    · rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right hp.capA py).trans (mul_lt_mul_of_pos_left cy (by positivity))
    · rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right hp.capB pz).trans (mul_lt_mul_of_pos_left (zy.trans_lt cy) (by positivity))
    · linarith only [hnorm]
  · refine ⟨d+e,by omega,?_,?_⟩
    · rw [hY,hy,pow_add];ring
    · rw [hB,hz,pow_add];ring

#print axioms strong_multiplier_gap
#print axioms profile_growth
end OMA.S_half_connected_spanning_subgraphs.Join

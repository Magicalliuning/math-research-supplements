import Mathlib

/-!
# Cross-length recovery from a ternary suffix
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/

namespace OneSuffix

/-- Arithmetic window with an arbitrary common prefix precision k.
The word length can be anywhere from k through 2k-1. -/
structure Range (k L x y : ℕ) : Prop where
  base : 6≤L
  lo : k≤L
  hi : L<2*k
  shift : 2*y^2+1=2*x^2+3^L
  top : 3^(L-1)≤x^2
  size : y^2<3^L

variable {k L x y z w P D a b : ℕ}

theorem sign_choice (_hk : 0<k) (hu : ¬3∣a) (hl : b≤a)
    (h : 2*b^2+1 ≡ 2*a^2+1 [MOD 3^k]) : 3^k∣a-b ∨ 3^k∣a+b := by
  have hi := Nat.pow_le_pow_left hl 2
  have hd := (Nat.modEq_iff_dvd' (by omega : 2*b^2+1≤2*a^2+1)).mp h
  have ht : 2*a^2+1-(2*b^2+1)=2*((a-b)*(a+b)) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [ht] at hd
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left hd
  by_cases ha : 3∣a+b
  · have ht : ¬3∣a-b := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left hc)
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_right hc)

theorem congruent {k u v : ℕ} (hu : u%3=1) (hv : v%3=1)
    (hh : 2*u^2+1 ≡ 2*v^2+1 [MOD 3^k]) : u ≡ v [MOD 3^k] := by
  have aux {s t : ℕ} (hs : s%3=1) (ht : t%3=1) (hle : s≤t)
      (he : 2*s^2+1 ≡ 2*t^2+1 [MOD 3^k]) : s ≡ t [MOD 3^k] := by
    by_cases h0 : k=0
    · subst k;simp [Nat.ModEq,Nat.mod_one]
    rcases sign_choice (by omega : 0<k) (by omega : ¬3∣t) hle he with hd|hd
    · exact (Nat.modEq_iff_dvd' hle).mpr hd
    · have := (dvd_pow_self 3 h0).trans hd
      omega
  rcases le_total u v with hl|hl
  · exact aux hu hv hl hh
  · exact (aux hv hu hl hh.symm).symm

def advance (P D a : ℕ) :=
  if (2*a^2+1)%(3*P)=2*D%(3*P) then a
  else if (2*(a+P)^2+1)%(3*P)=2*D%(3*P) then a+P
  else a+2*P

def lift (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => advance (3^(i+1)) D (lift D i)

/-- Correctness can be proved relative to any witness. No assumption
that a particular low suffix extends to a window is needed by the code. -/
theorem lift_next {k P y D : ℕ} (hk : 0<k) (hp : P=3^k) (hy : y%3=1)
    (h : 2*y^2+1 ≡ 2*D [MOD 3*P]) :
    advance P D (y%P)=y%(3*P) := by
  have hu : 3∣P := by rw [hp];exact dvd_pow_self 3 hk.ne'
  have h0 : 0<P := by rw [hp];positivity
  have hs : y%P%3=1 := by rw [Nat.mod_mod_of_dvd y hu,hy]
  have hv : 3*P=3^(k+1) := by rw [hp,pow_succ']
  have ha (z : ℕ) (hz : z%3=1) (hl : z<3*P)
      (he : (2*z^2+1)%(3*P)=2*D%(3*P)) : z=y%(3*P) := by
    have hf : 2*z^2+1 ≡ 2*y^2+1 [MOD 3*P] := (show 2*z^2+1 ≡ 2*D [MOD 3*P] from he).trans h.symm
    rw [hv] at hf
    have heq : z ≡ y [MOD 3*P] := by rw [hv];exact congruent hz hy hf
    exact (Nat.mod_eq_of_lt hl).symm.trans heq
  have ht := Nat.mod_lt y h0
  unfold advance
  split
  · exact ha _ hs (by omega) (by assumption)
  split
  · exact ha _ (by omega) (by omega) (by assumption)
  have ht' := Nat.mod_lt y (show 0<3*P by positivity)
  have he := Nat.mod_add_div (y%(3*P)) P
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left P 3)] at he
  have hm := Nat.mod_lt (y/P) (by decide : 0<3)
  rw [mul_comm 3 P,Nat.mod_mul_right_div_self] at he
  have hh : (2*(y%(3*P))^2+1)%(3*P)=2*D%(3*P) := by
    have hy' : y%(3*P) ≡ y [MOD 3*P] := Nat.mod_mod _ _
    exact (((hy'.pow 2).mul_left 2).add_right 1).trans h
  rcases (by omega : y/P%3=0 ∨ y/P%3=1 ∨ y/P%3=2) with hq|hq|hq
  · rw [hq,mul_zero,add_zero,mul_comm P 3] at he
    rw [←he] at hh
    contradiction
  · rw [hq,mul_one,mul_comm P 3] at he
    rw [←he] at hh
    contradiction
  · rw [hq,mul_comm P 2,mul_comm P 3] at he
    exact he

theorem lift_spec {D y i : ℕ} (hy : y%3=1) (h : 2*y^2+1 ≡ 2*D [MOD 3^(i+1)]) :
    lift D i=y%3^(i+1) := by
  induction i with
  | zero => simp [lift,hy]
  | succ i ih =>
    have hh := h.of_dvd (pow_dvd_pow 3 (show i+1 ≤ i+1+1 by omega))
    rw [lift,ih hh,pow_succ' 3 (i+1)]
    rw [pow_succ' 3 (i+1)] at h
    exact lift_next (by omega : 0 < i+1) rfl hy h

end OneSuffix

namespace OneSuffix
variable {k L x y : ℕ}

def decodeY (k D : ℕ) : ℕ :=
  let a := lift D (k-1)
  let b := 3^k-a
  if 3*min a b < 3^k then min a b else max a b

def decodeL (k D : ℕ) := Nat.log 3 (2*(decodeY k D)^2+1)
def decodeX (k D : ℕ) := Nat.sqrt ((2*(decodeY k D)^2+1-3^(decodeL k D))/2)

theorem Range.shape (h : Range k L x y) :
    0<y ∧ y<3^k ∧ (3*y<3^k ∨ 3^k<2*y ∧ 3*y<2*3^k) := by
  have he := h.shift
  have ht := h.top
  have hb := h.base
  have hi := h.hi
  have hs := h.size
  have hz : 3≤(3:ℕ)^(L-1) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤L-1)
  have hy : 0<y := by
    by_contra! hh
    rw [show y=0 by omega] at he
    omega
  have hkk : 3≤(3:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤k)
  have hp : (3:ℕ)^(2*k)=(3^k)^2 := by rw [mul_comm 2 k,pow_mul]
  have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi.le
  rw [hp] at hh
  have hu : y<3^k := by
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    omega
  refine ⟨hy,hu,?_⟩
  rcases (by omega : L+2≤2*k ∨ L+1=2*k) with hn|hn
  · have hq := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
    rw [hp,pow_add] at hq
    left
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    nlinarith
  · have hq : (3:ℕ)^L*3=(3^k)^2 := by rw [←pow_succ,hn,hp]
    have h0 : (3:ℕ)^(L-1)*3=3^L := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤L)]
    right
    constructor
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith

theorem Range.residue (h : Range k L x y) :
    lift (x^2%3^k) (k-1)=y ∨ lift (x^2%3^k) (k-1)=3^k-y := by
  have hk := h.hi
  have h0 := h.base
  have he := h.shift
  have hm := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 h.lo)
  have hu : x^2%3^k ≡ x^2 [MOD 3^k] := Nat.mod_mod _ _
  have hs : 2*y^2+1 ≡ 2*(x^2%3^k) [MOD 3^k] := by
    rw [he]
    simpa only [add_zero] using (hu.symm.mul_left 2).add hm
  have h3 : 3∣3^k := dvd_pow_self 3 (by omega)
  have hb : 3∣x^2 := by
    have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with h|h|h <;> rw [h] <;> decide
    have := sq3 x
    have := sq3 y
    have hl : 3∣3^L := dvd_pow_self _ (by omega)
    omega
  have hv : ¬3∣y := by
    have hl : 3∣3^L := dvd_pow_self _ (by omega)
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    omega
  have hx := h.shape
  have go {z : ℕ} (hz : z%3=1) (hz' : z<3^k) (hh : 2*z^2+1 ≡ 2*(x^2%3^k) [MOD 3^k]) :
      lift (x^2%3^k) (k-1)=z := by
    have hp := lift_spec (i:=k-1) hz (by rwa [Nat.sub_add_cancel (by omega : 1≤k)] : 2*z^2+1 ≡ 2*(x^2%3^k) [MOD 3^(k-1+1)])
    rwa [Nat.sub_add_cancel (by omega : 1≤k),Nat.mod_eq_of_lt hz'] at hp
  rcases (by omega : y%3=1 ∨ y%3=2) with h1|h1
  · exact .inl (go h1 hx.2.1 hs)
  · right
    apply go (by omega) (by omega)
    have h2 : (3^k-y)^2 ≡ y^2 [MOD 3^k] := by
      rw [Nat.modEq_iff_dvd]
      push_cast [hx.2.1.le]
      exact ⟨2*y-(3:ℤ)^k,by ring⟩
    exact ((h2.mul_left 2).add_right 1).trans hs

theorem read (h : Range k L x y) :
    let D := x^2%3^k
    decodeY k D=y ∧ decodeL k D=L ∧ decodeX k D=x := by
  let D := x^2%3^k
  have hy : decodeY k D=y := by
    have := h.shape
    unfold decodeY D
    rcases h.residue with hr|hr <;> simp only [hr] <;> split <;> omega
  have hl : decodeL k D=L := by
    unfold decodeL
    rw [hy]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have := h.shift;omega
    · rw [pow_succ 3 L]
      have := h.size
      omega
  refine ⟨hy,hl,?_⟩
  change decodeX k D=x
  unfold decodeX
  rw [hl,hy,h.shift,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2),sq x]
  exact Nat.sqrt_eq x

theorem across {J z w : ℕ} (h : Range k L x y) (g : Range k J z w)
    (he : x^2%3^k=z^2%3^k) : L=J ∧ x=z ∧ y=w := by
  have hu := read h
  have hv := read g
  dsimp only at hu hv
  rw [he] at hu
  exact ⟨hu.2.1.symm.trans hv.2.1,hu.2.2.symm.trans hv.2.2,hu.1.symm.trans hv.1⟩

end OneSuffix

namespace OneSuffix

def Check (k D : ℕ) : Prop :=
  let L := decodeL k D
  let x := decodeX k D
  let y := decodeY k D
  6≤L ∧ k≤L ∧ L<2*k ∧ 2*y^2+1=2*x^2+3^L ∧
  3^(L-1)≤x^2 ∧ y^2<3^L ∧ x^2%3^k=D ∧
  ∀ i : Fin L, x^2/3^i.val%3≤1

instance (k D : ℕ) : Decidable (Check k D) := by unfold Check;infer_instance

def accepts (k D : ℕ) : Bool := decide (Check k D)

theorem check_iff (k D : ℕ) : accepts k D=true ↔
    ∃ L x y, Range k L x y ∧ x^2%3^k=D ∧ ∀ i : ℕ, x^2/3^i%3≤1 := by
  rw [accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hl,hu,he,ht,hs,hD,hc⟩
    refine ⟨_,_,_,⟨hb,hl,hu,he,ht,hs⟩,hD,?_⟩
    intro i
    by_cases h : i<decodeL k D
    · exact hc ⟨i,h⟩
    have hl' : (decodeX k D)^2<3^(decodeL k D) := by omega
    rw [Nat.div_eq_of_lt (hl'.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))]
    decide
  · rintro ⟨L,x,y,h,rfl,hc⟩
    obtain ⟨hy,hl,hx⟩ := read h
    unfold Check
    dsimp only
    rw [hy,hl,hx]
    exact ⟨h.base,h.lo,h.hi,h.shift,h.top,h.size,rfl,fun i => hc i⟩

theorem encode_word {L X : ℕ} (hp : 0<L) (hl : 3^(L-1)≤X) (hu : X<3^L)
    (hd : ∀ i, X/3^i%3≤1) :
    ∃ w : List ℕ, w.length=L ∧ w.getLast?=some 1 ∧ (∀ d∈w,d≤1) ∧ Nat.ofDigits 3 w=X := by
  induction L generalizing X with
  | zero => omega
  | succ L ih =>
    have hx := hd 0
    rw [pow_zero,Nat.div_one] at hx
    rw [Nat.add_sub_cancel] at hl
    rw [pow_succ] at hu
    rcases Nat.eq_zero_or_pos L with hz|hz
    · subst L
      have he : X=1 := by omega
      exact ⟨[1],rfl,rfl,by simp,by simp [he,Nat.ofDigits]⟩
    have hs : 3^(L-1)≤X/3 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
      rwa [←pow_succ,Nat.sub_add_cancel hz]
    have hc (i : ℕ) : X/3/3^i%3≤1 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact hd _
    obtain ⟨w,hw,hg,ha,he⟩ := ih hz hs (by omega) hc
    refine ⟨X%3::w,by simp [hw],?_,?_,?_⟩
    · cases w with
      | nil => simp at hg
      | cons b w => simpa using hg
    · intro d h
      rcases List.mem_cons.mp h with rfl|h
      · exact hx
      · exact ha d h
    · rw [Nat.ofDigits_cons,he,Nat.mod_add_div]

theorem inputs {w : List ℕ} (hd : ∀ d∈w,d≤1) :
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w+3^w.length ∧
    2*Nat.ofDigits 3 w<3^w.length ∧ ∀ i, Nat.ofDigits 3 w/3^i%3≤1 := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons a w ih =>
    obtain ⟨he,hs,hc⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha := hd a (by simp)
    rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    refine ⟨by omega,by omega,?_⟩
    intro i
    cases i with
    | zero => rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
        Nat.div_eq_of_lt (by omega : a<3),zero_add]
      exact hc i

theorem to_range {k x y : ℕ} {w : List ℕ}
    (hb : 6≤w.length) (hl : k≤w.length) (hu : w.length<2*k)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) :
    Range k w.length x y ∧ ∀ i, x^2/3^i%3≤1 := by
  have top (u : List ℕ) (h : u.getLast?=some 1) :
      3^(u.length-1)≤Nat.ofDigits 3 u := by
    induction u with
    | nil => simp at h
    | cons a u ih =>
      cases u with
      | nil => simp at h; simp [h,Nat.ofDigits]
      | cons b u =>
        have hs := ih (by simpa using h)
        rw [List.length_cons,Nat.add_sub_cancel,List.length_cons,pow_succ',
          Nat.ofDigits_cons]
        rw [List.length_cons,Nat.add_sub_cancel] at hs
        omega
  have hh := top w ht
  have hc := inputs hd
  rw [hx] at hh
  rw [hx,hy] at hc
  exact ⟨⟨hb,hl,hu,hc.1,hh,by omega⟩,hc.2.2⟩

theorem words_iff (k D : ℕ) : accepts k D=true ↔
    ∃ w : List ℕ, 6≤w.length ∧ k≤w.length ∧ w.length<2*k ∧ w.getLast?=some 1 ∧
      (∀ d∈w,d≤1) ∧ Nat.ofDigits 3 w%3^k=D ∧ IsSquare (Nat.ofDigits 3 w) ∧
      IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  rw [check_iff]
  constructor
  · rintro ⟨L,x,y,h,rfl,hc⟩
    have he := h.shift
    have hs := h.size
    obtain ⟨w,hw,ht,hd,hx⟩ := encode_word (by have := h.base;omega)
      h.top (by omega) hc
    have hy := (inputs hd).1
    rw [hx,hw] at hy
    refine ⟨w,hw.symm ▸ h.base,hw.symm ▸ h.lo,hw.symm ▸ h.hi,ht,hd,by rw [hx],⟨x,?_⟩,⟨y,?_⟩⟩
    · rw [hx,sq]
    · rw [←sq];omega
  · rintro ⟨w,hb,hl,hu,ht,hd,hD,⟨x,hx⟩,⟨y,hy⟩⟩
    rw [←sq] at hx hy
    rw [hx] at hD
    obtain ⟨h,hc⟩ := to_range hb hl hu ht hd hx hy
    exact ⟨_,_,_,h,hD,hc⟩

end OneSuffix

namespace OneSuffix

def codes : ℕ → List ℕ
  | 0 => [0]
  | s+1 => (codes s).map (fun x => 3*x) ++ (codes s).map (fun x => 3*x+1)

theorem code_count (s : ℕ) : (codes s).length=2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [codes,List.length_append,List.length_map,List.length_map,ih,pow_succ]
    omega

theorem covers {X : ℕ} (h : ∀ i, X/3^i%3≤1) (s : ℕ) : X%3^s∈codes s := by
  induction s generalizing X with
  | zero => simp [codes,Nat.mod_one]
  | succ s ih =>
    have hc : ∀ i, X/3/3^i%3≤1 := by
      intro i
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact h _
    have hu := ih hc
    have hh := Nat.mod_add_div (X%(3*3^s)) 3
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hh
    have hf := h 0
    rw [pow_zero,Nat.div_one] at hf
    rw [pow_succ',codes,List.mem_append,List.mem_map,List.mem_map]
    rcases (by omega : X%3=0 ∨ X%3=1) with hz|hz
    · exact .inl ⟨_,hu,by omega⟩
    · exact .inr ⟨_,hu,by omega⟩

/-- d fixes any r low trits. The number of trials is exactly 2^s
before short-circuiting, irrespective of the number of possible lengths. -/
def sweep (r s d : ℕ) :=
  (codes s).any fun z => accepts (r+s) (d+3^r*z)

theorem sweep_iff {r s d : ℕ} (hd : d<3^r) :
    sweep r s d=true ↔
      ∃ w : List ℕ, 6≤w.length ∧ r+s≤w.length ∧ w.length<2*(r+s) ∧ w.getLast?=some 1 ∧
      (∀ a∈w,a≤1) ∧ Nat.ofDigits 3 w%3^r=d ∧ IsSquare (Nat.ofDigits 3 w) ∧
      IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  rw [sweep,List.any_eq_true]
  constructor
  · rintro ⟨z,_,ha⟩
    obtain ⟨w,h1,h2,h3,h4,h5,h6,h7,h8⟩ := (words_iff _ _).mp ha
    refine ⟨w,h1,h2,h3,h4,h5,?_,h7,h8⟩
    have ht := congrArg (fun x => x%3^r) h6
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : r ≤ r+s)),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd] at ht
    exact ht
  · rintro ⟨w,h1,h2,h3,h4,h5,h6,h7,h8⟩
    let X := Nat.ofDigits 3 w
    have hc : ∀ i, X/3^r/3^i%3≤1 := by
      intro i
      rw [Nat.div_div_eq_div_mul,←pow_add]
      exact (inputs h5).2.2 _
    refine ⟨_,covers hc s,(words_iff _ _).mpr ⟨w,h1,h2,h3,h4,h5,?_,h7,h8⟩⟩
    have ht := Nat.mod_add_div (X%(3^r*3^s)) (3^r)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←pow_add] at ht
    rw [←h6]
    exact ht.symm

theorem fixed_valuation {v s : ℕ} {w : List ℕ} {x y : ℕ}
    (hb : 6≤w.length) (hl : 2*v+1+s≤w.length) (hu : w.length<2*(2*v+1+s))
    (ht : w.getLast?=some 1) (hd : ∀ a∈w,a≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hv : ∃ z, x=3^v*z ∧ ¬3∣z) :
    sweep (2*v+1) s (3^(2*v))=true := by
  have hp : 3^(2*v)<(3:ℕ)^(2*v+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine (sweep_iff hp).mpr ⟨w,hb,hl,hu,ht,hd,?_,⟨x,by rw [hx,sq]⟩,⟨y,by rw [hy,sq]⟩⟩
  obtain ⟨z,hz,hn⟩ := hv
  have ht' : z^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : z%3=1 ∨ z%3=2) with he|he <;> rw [he]
  rw [hx,hz,mul_pow,←pow_mul,mul_comm v 2,pow_succ 3 (2*v),
    Nat.mul_mod_mul_left,ht',mul_one]

theorem all_lengths (k : ℕ) :
    sweep 2 k 0=true ↔
      ∃ w : List ℕ, 6≤w.length ∧ 2+k≤w.length ∧ w.length<2*(2+k) ∧ w.getLast?=some 1 ∧
      (∀ a∈w,a≤1) ∧ IsSquare (Nat.ofDigits 3 w) ∧ IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  rw [sweep_iff (by decide : 0<3^2)]
  constructor
  · rintro ⟨w,h1,h2,h3,h4,h5,_,h6,h7⟩
    exact ⟨w,h1,h2,h3,h4,h5,h6,h7⟩
  rintro ⟨w,h1,h2,h3,h4,h5,⟨x,hx⟩,⟨y,hy⟩⟩
  refine ⟨w,h1,h2,h3,h4,h5,?_,⟨x,hx⟩,⟨y,hy⟩⟩
  rw [←sq] at hx hy
  have he := (inputs h5).1
  rw [hx,hy] at he
  have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with h|h|h <;> rw [h] <;> decide
  have := sq3 x
  have := sq3 y
  have hl : 3∣3^w.length := dvd_pow_self _ (by omega)
  have hd : 3∣x := Nat.prime_three.dvd_of_dvd_pow (by omega : 3∣x^2)
  rw [hx]
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd hd 2)

end OneSuffix

namespace OneSuffix

def statement : Prop :=
  ¬∃ m : ℕ, 0 < m ∧ IsSquare m ∧ 2∉Nat.digits 3 m ∧
    IsSquare (Nat.ofDigits 3 ((Nat.digits 3 m).map (fun d => d+1)))

theorem short :
    ∀ n : Fin 6, ∀ x y : Fin 16,
      0<n.val → 3^(n.val-1)≤x.val^2 → y.val^2<3^n.val →
      2*y.val^2+1≠2*x.val^2+3^n.val := by decide +kernel

theorem dyadic {L : ℕ} (h : 6≤L) :
    ∃ j : ℕ, 6*2^j≤L ∧ L<2*(6*2^j) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hl : L<12
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨j,hj,hb⟩ := ih (L/2) (by omega) (by omega)
    exact ⟨j+1,by rw [pow_succ];omega,by rw [pow_succ];omega⟩

theorem positive {w : List ℕ} (ht : w.getLast?=some 1) :
    0<Nat.ofDigits 3 w := by
  obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp ht
  rw [Nat.ofDigits_append,Nat.ofDigits_singleton]
  positivity

theorem word_to_nat {w : List ℕ} (ht : w.getLast?=some 1) (hd : ∀ a∈w,a≤1)
    (hx : IsSquare (Nat.ofDigits 3 w)) (hy : IsSquare (Nat.ofDigits 3 (w.map (·+1)))) :
    ¬statement := by
  have he : Nat.digits 3 (Nat.ofDigits 3 w)=w := by
    apply Nat.digits_ofDigits 3 (by decide)
    · intro d hm;have := hd d hm;omega
    · intro hn
      have := List.getLast?_eq_some_getLast hn
      rw [ht] at this
      have := Option.some.inj this
      omega
  intro h
  apply h
  refine ⟨_,positive ht,hx,?_,?_⟩
  · rw [he]
    exact fun hm => (by have := hd 2 hm;omega)
  · rw [he]
    exact hy

theorem nat_to_word {m : ℕ} (hp : 0 < m) (hx : IsSquare m) (hd : 2∉Nat.digits 3 m)
    (hy : IsSquare (Nat.ofDigits 3 ((Nat.digits 3 m).map (·+1)))) :
    6≤(Nat.digits 3 m).length ∧ (Nat.digits 3 m).getLast?=some 1 ∧
      (∀ d∈Nat.digits 3 m,d≤1) ∧ IsSquare (Nat.ofDigits 3 (Nat.digits 3 m)) := by
  let w := Nat.digits 3 m
  have hn : w≠[] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne'
  have ht : w.getLast hn ≠ 0 := Nat.getLast_digit_ne_zero 3 hp.ne'
  have h1 (d : ℕ) (hm : d∈w) : d≤1 := by
    have hh := Nat.digits_lt_base (by decide : 1<3) (show d∈Nat.digits 3 m from hm)
    by_contra! hh'
    exact hd ((show d=2 by omega) ▸ hm)
  have he := h1 _ (List.getLast_mem hn)
  have ht' : w.getLast?=some 1 := by
    rw [List.getLast?_eq_some_getLast hn]
    congr 1
    omega
  have h2 : IsSquare (Nat.ofDigits 3 w) := by unfold w; rwa [Nat.ofDigits_digits]
  refine ⟨?_,ht',h1,h2⟩
  obtain ⟨x,hx⟩ := h2
  obtain ⟨y,hy⟩ := hy
  change Nat.ofDigits 3 (w.map (·+1))=y*y at hy
  rw [←sq] at hx hy
  obtain ⟨hs,hu,_⟩ := inputs h1
  rw [hx,hy] at hs
  rw [hx] at hu
  have hl : 3^(w.length-1)≤x^2 := by
    have h := Nat.pow_length_le_mul_ofDigits (b:=1) hn ht
    rw [hx] at h
    change 3^w.length≤3*x^2 at h
    have hw := List.length_pos_iff.mpr hn
    have he : 3^w.length=3^(w.length-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel hw]
    omega
  change 6≤w.length
  by_contra! hh
  have hb := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show w.length≤5 by omega)
  have h3 : x<16 := by nlinarith
  have h4 : y<16 := by nlinarith
  exact short ⟨w.length,hh⟩ ⟨x,h3⟩ ⟨y,h4⟩ (List.length_pos_iff.mpr hn) hl
    (show y^2<3^w.length by omega) hs

/-- No parity, primitivity, trailing zero or return hypothesis remains. -/
theorem main : statement ↔ ∀ j : ℕ, sweep 2 (6*2^j-2) 0=false := by
  constructor
  · intro h j
    cases he : sweep 2 (6*2^j-2) 0 with
    | false => rfl
    | true =>
      obtain ⟨w,_,_,_,ht,hd,hx,hy⟩ := (all_lengths _).mp he
      exact (word_to_nat ht hd hx hy h).elim
  · intro h
    rintro ⟨m,hp,hx,hd,hy⟩
    obtain ⟨hl,ht,hb,hx'⟩ := nat_to_word hp hx hd hy
    obtain ⟨j,h1,h2⟩ := dyadic hl
    have hv : 0<(2:ℕ)^j := by positivity
    have he := (all_lengths (6*2^j-2)).mpr
      ⟨Nat.digits 3 m,hl,by omega,by omega,ht,hb,hx',hy⟩
    rw [h] at he
    contradiction

-- A genuine arithmetic window can be reconstructed even with a forbidden digit.
example : Range 9 16 4611 6541 := by
  constructor <;> decide
example : decodeY 9 (4611^2%3^9)=6541 ∧ decodeL 9 (4611^2%3^9)=16 ∧
    decodeX 9 (4611^2%3^9)=4611 ∧ accepts 9 (4611^2%3^9)=false := by
  decide +kernel

end OneSuffix

#print axioms OneSuffix.Range
#print axioms OneSuffix.sign_choice
#print axioms OneSuffix.congruent
#print axioms OneSuffix.advance
#print axioms OneSuffix.lift
#print axioms OneSuffix.lift_next
#print axioms OneSuffix.lift_spec
#print axioms OneSuffix.decodeY
#print axioms OneSuffix.decodeL
#print axioms OneSuffix.decodeX
#print axioms OneSuffix.Range.shape
#print axioms OneSuffix.Range.residue
#print axioms OneSuffix.read
#print axioms OneSuffix.across
#print axioms OneSuffix.Check
#print axioms OneSuffix.accepts
#print axioms OneSuffix.check_iff
#print axioms OneSuffix.encode_word
#print axioms OneSuffix.inputs
#print axioms OneSuffix.to_range
#print axioms OneSuffix.words_iff
#print axioms OneSuffix.codes
#print axioms OneSuffix.code_count
#print axioms OneSuffix.covers
#print axioms OneSuffix.sweep
#print axioms OneSuffix.sweep_iff
#print axioms OneSuffix.fixed_valuation
#print axioms OneSuffix.all_lengths
#print axioms OneSuffix.statement
#print axioms OneSuffix.short
#print axioms OneSuffix.dyadic
#print axioms OneSuffix.positive
#print axioms OneSuffix.word_to_nat
#print axioms OneSuffix.nat_to_word
#print axioms OneSuffix.main

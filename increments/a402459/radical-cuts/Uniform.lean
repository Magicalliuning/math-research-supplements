import Window

namespace RadicalCut

/-- Offset i, distance d, width r. Includes ordinary overlapping periods. -/
def Pair (X i d r : ℕ) : Prop :=
  block X i r=block X (i+d) r ∨
    2*(block X i r+block X (i+d) r)+1=3^r

def Run (X s r : ℕ) : Prop :=
  block X s r=0 ∨ 2*block X s r+1=3^r

theorem pair_bound {m L x y i d r v : ℕ} (h : Control m L) (hw : Window L x y)
    (hh : Clean L (x^2)) (hd : 0<d) (hr : 0<r) (hl : i+d+r≤L)
    (hv : 3^v∣x) (he : Pair (x^2) i d r) :
    (3^(i+d+r)∣x^2 ∧ 2*m*(i+d+r)<(m+2)*L) ∨
    2*m*(r+v)<(m+2)*L+2*m*d := by
  obtain ⟨hp,hz,_,_,_⟩ := hw.positive
  have hd' := Nat.one_lt_pow hd.ne' (by decide : 1<(3:ℕ))
  have hu : 3^d*3≤(3:ℕ)^L := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rcases he with hh'|hh'
  · rcases difference rfl hd (hw.initial (by omega : i+d<L)) hh' with h0|⟨A,B,ha,hb,hB,hc⟩
    · exact .inl ⟨h0,initial_zero h hw h0 hl⟩
    · exact .inr (h.gap ha hb hB (by omega) (by omega) (by omega) hp hz hc (by omega) hv)
  · obtain ⟨A,B,ha,hb,hB,hc⟩ :=
      complement (hh i (by omega)) (hh (i+d) (by omega)) hh'
    exact .inr (h.gap ha hb hB (by omega) (by omega) (by omega) hp hz hc (by omega) hv)

theorem run_bound {m L x y s r v : ℕ} (h : Control m L) (hw : Window L x y)
    (hh : Clean L (x^2)) (hl : s+r≤L) (hv : 3^v∣x) (he : Run (x^2) s r) :
    (3^(s+r)∣x^2 ∧ 2*m*(s+r)<(m+2)*L) ∨ 2*m*(r+v)<(m+2)*L := by
  rcases he with ht|ht
  · exact zeroes h hw hl hv ht
  · exact .inr (one h hw (by omega) hv (hh _ (by omega)) ht)

theorem Window.from_word {w : List ℕ} {x y : ℕ}
    (hd : ∀ d∈w, d≤1) (hl : w.getLast?=some 1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) :
    Window w.length x y ∧ Clean w.length (x^2) := by
  have top (v : List ℕ) (ht : v.getLast?=some 1) : 0<v.length ∧ 3^v.length≤3*Nat.ofDigits 3 v := by
    induction v with
    | nil => simp at ht
    | cons a v ih =>
      cases v with
      | nil => simp at ht; simp [ht,Nat.ofDigits]
      | cons d v =>
        have hh := ih (by simpa using ht)
        rw [List.length_cons,Nat.ofDigits_cons,pow_succ]
        omega
  have scan (v : List ℕ) (h : ∀ d∈v, d≤1) :
      2*Nat.ofDigits 3 (v.map (·+1))+1=2*Nat.ofDigits 3 v+3^v.length ∧
      2*Nat.ofDigits 3 v<3^v.length ∧ Clean v.length (Nat.ofDigits 3 v) := by
    induction v with
    | nil => simp [Nat.ofDigits,Clean]
    | cons a v ih =>
      obtain ⟨h1,h2,h3⟩ := ih (fun d hd => h d (by simp [hd]))
      have ha := h a (by simp)
      rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      refine ⟨by omega,by omega,?_⟩
      intro k hk
      cases k with
      | zero => simp [Nat.mod_one]
      | succ k =>
        have hh := h3 k (by omega)
        rw [pow_succ']
        have hs := Nat.mod_add_div ((a+3*Nat.ofDigits 3 v)%(3*3^k)) 3
        rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,
          Nat.add_mul_div_left _ _ (by decide : 0<3),Nat.div_eq_of_lt (by omega : a<3),
          zero_add] at hs
        omega
  have ht := top w hl
  have hv := scan w hd
  rw [hx] at ht
  rw [hx,hy] at hv
  exact ⟨⟨ht.1,hv.1,ht.2,hv.2.1⟩,hv.2.2⟩

theorem uniform (m : ℕ) (hm : 0<m) :
    ∃ C : ℕ, ∀ w : List ℕ, ∀ x y v : ℕ, C<w.length →
    (∀ d∈w,d≤1) → w.getLast?=some 1 → Nat.ofDigits 3 w=x^2 →
    Nat.ofDigits 3 (w.map (·+1))=y^2 → 3^v∣x →
    4*m*v < (m+2)*w.length ∧
    (∀ s r, s+r≤w.length → Run (x^2) s r →
      2*m*r<(m+2)*w.length ∧
      (¬3^(s+r)∣x^2 → 2*m*(r+v)<(m+2)*w.length)) ∧
    (∀ i d r, 0<d → 0<r → i+d+r≤w.length → Pair (x^2) i d r →
      2*m*r<(m+2)*w.length+2*m*d ∧ 4*m*r<(3*m+2)*w.length ∧
      4*m*r+2*m*i<(3*m+2)*w.length ∧
      (¬3^(i+d+r)∣x^2 → 2*m*(r+v)<(m+2)*w.length+2*m*d ∧
        4*m*r+2*m*(i+v)<(3*m+2)*w.length)) := by
  obtain ⟨C,hC⟩ := all_cuts m hm
  refine ⟨C,?_⟩
  intro w x y v hl hd hh hx hy hv
  obtain ⟨hw,hclean⟩ := Window.from_word hd hh hx hy
  have hc := hC _ hl
  refine ⟨tail hc hw hv,?_,?_⟩
  · intro s r hs he
    rcases run_bound hc hw hclean hs hv he with ⟨h0,h1⟩|h1
    · exact ⟨by linarith only [h1,Nat.zero_le (m*s)],fun hn => (hn h0).elim⟩
    · exact ⟨by linarith only [h1,Nat.zero_le (m*v)],fun _ => h1⟩
  · intro i d r hd' hr hi he
    have h := pair_bound hc hw hclean hd' hr hi hv he
    have h1 : 2*m*r<(m+2)*w.length+2*m*d := by
      rcases h with ⟨_,ht⟩|ht
      · linarith only [ht,Nat.zero_le (m*i),Nat.zero_le (m*d)]
      · linarith only [ht,Nat.zero_le (m*v)]
    have hu := Nat.mul_le_mul_left (2*m) hi
    refine ⟨h1,?_,?_,?_⟩
    · linarith only [h1,hu,Nat.zero_le (m*i)]
    · linarith only [h1,hu]
    · intro hn
      have he' := h.resolve_left (fun h => hn h.1)
      exact ⟨he',by linarith only [he',hu]⟩

end RadicalCut

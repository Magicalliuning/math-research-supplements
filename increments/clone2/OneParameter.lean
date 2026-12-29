import Quartic

/-! Adaptive and common fourth-degree corrections on convex moment families. -/
noncomputable section
namespace Clone2.Quartic

def mix (u : ℝ) (m n : Data) : Data :=
  ⟨u*m.base+(1-u)*n.base,u*m.d+(1-u)*n.d,u*m.e+(1-u)*n.e⟩

def radius (m : Data) := Real.sqrt (m.d^2-m.e*m.base)
def left (m : Data) := (m.d-radius m)/m.e
def right (m : Data) := (m.d+radius m)/m.e

theorem feasible (m : Data) (hp : 0 < m.e) (h : m.passes) (r : ℝ) :
    m.cost r ≤ 0 ↔ left m ≤ r ∧ r ≤ right m := by
  have he : m.e*m.base ≤ m.d^2 := by simpa [Data.passes,hp.ne'] using h
  have hr : (radius m)^2 = m.d^2-m.e*m.base := Real.sq_sqrt (sub_nonneg.mpr he)
  have hn : 0 ≤ radius m := Real.sqrt_nonneg _
  rw [left,right,div_le_iff₀ hp,le_div_iff₀ hp]
  have hs := square m r
  constructor
  · intro hc
    have ha := mul_nonpos_of_nonneg_of_nonpos hp.le hc
    constructor
    · by_contra! hd
      nlinarith only [ha,hr,hs,hn,hd]
    · by_contra! hd
      nlinarith only [ha,hr,hs,hn,hd]
  · rintro ⟨h1,h2⟩
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hr,hs,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem mix_cost (u : ℝ) (m n : Data) (r : ℝ) :
    (mix u m n).cost r = u*m.cost r+(1-u)*n.cost r := by
  unfold Data.cost mix
  ring

theorem overlap (m n : Data) (hm : 0 < m.e) (hn : 0 < n.e)
    (pm : m.passes) (pn : n.passes)
    (hall : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (mix u m n).passes) : left m ≤ right n := by
  by_contra! bad
  let r := (left m + right n)/2
  have h1 : r < left m := by unfold r;linarith
  have h2 : right n < r := by unfold r;linarith
  have p1 : 0 < m.cost r := lt_of_not_ge fun h => h1.not_ge ((feasible m hm pm r).mp h).1
  have p2 : 0 < n.cost r := lt_of_not_ge fun h => h2.not_ge ((feasible n hn pn r).mp h).2
  rw [left,lt_div_iff₀ hm] at h1
  rw [right,div_lt_iff₀ hn] at h2
  let a := m.d-r*m.e
  let b := r*n.e-n.d
  have ha : 0 < a := by unfold a;linarith only [h1,show 0 ≤ radius m from Real.sqrt_nonneg _]
  have hb : 0 < b := by unfold b;linarith only [h2,show 0 ≤ radius n from Real.sqrt_nonneg _]
  let u := b/(a+b)
  have hu : 0 < u := div_pos hb (add_pos ha hb)
  have hv : u < 1 := (div_lt_one (add_pos ha hb)).mpr (by linarith)
  have hw := sub_pos.mpr hv
  let k := mix u m n
  have hd : k.d = k.e*r := by
    have eq : u * (a+b) = b := div_mul_cancel₀ _ (add_pos ha hb).ne'
    unfold a b at eq
    dsimp [k,mix]
    linarith only [eq]
  have hk : 0 < k.e := add_pos (mul_pos hu hm) (mul_pos hw hn)
  have hf : 0 < k.cost r := by
    rw [show k = mix u m n from rfl,mix_cost]
    exact add_pos (mul_pos hu p1) (mul_pos hw p2)
  have he : k.e*k.base ≤ k.d^2 := by
    have ht : k.passes := hall u hu.le hv.le
    simpa [Data.passes,hk.ne'] using ht
  have sq := square k r
  rw [hd,sub_self] at sq
  linarith only [sq,mul_pos hk hf,show k.e*k.base ≤ (k.e*r)^2 from hd ▸ he]

theorem common (S : Set Data) (reg : ∀ m ∈ S, m.regular)
    (closed : ∀ m ∈ S, ∀ n ∈ S, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → mix u m n ∈ S) :
    (∀ m ∈ S, m.passes) ↔ ∃ r, ∀ m ∈ S, m.cost r ≤ 0 := by
  constructor
  · intro h
    let L := {l | ∃ m ∈ S, 0 < m.e ∧ l = left m}
    have high (n : Data) (hn : n ∈ S) (he : 0 < n.e) : right n ∈ upperBounds L := by
      rintro _ ⟨m,hM,hp,rfl⟩
      exact overlap m n hp he (h m hM) (h n hn) fun u hu hv => h _ (closed m hM n hn u hu hv)
    refine ⟨sSup L, fun m hm => ?_⟩
    rcases (reg m hm).1.eq_or_lt with he|he
    · have hz := (reg m hm).2 he.symm
      have ht := h m hm
      simpa [Data.cost,he.symm,hz] using
        (show m.base ≤ 0 by simpa [Data.passes,he.symm] using ht)
    · have hl : left m ∈ L := ⟨m,hm,he,rfl⟩
      exact (feasible m he (h m hm) _).mpr
        ⟨le_csSup ⟨_,high m hm he⟩ hl, csSup_le ⟨_,hl⟩ (high m hm he)⟩
  · rintro ⟨r,h⟩ m hm
    exact (best _ (reg m hm)).mpr ⟨r,h m hm⟩

end Clone2.Quartic

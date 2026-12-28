import Raw

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

variable {u : ℕ → P} {m k n : ℕ} {v : P}

def dil (c : ℝ) (v : P) : P := ⟨c*v.x,c*v.y⟩

theorem chord (ha : Body u n a) (hb : Body u n b) {x y : ℝ}
    (px : 0 ≤ x) (py : 0 ≤ y) (h : x+y=1) : Body u n ⟨x,y⟩ := by
  have e : (⟨x,y⟩ : P)=mixP a b y := by simp [a,b,mixP];linarith only [h]
  rw [e];exact .blend ha hb y py (by linarith)

theorem triangle (ha : Body u n a) (hb : Body u n b) (ho : Body u n O)
    (px : 0 ≤ v.x) (py : 0 ≤ v.y) (h : v.x+v.y≤1) : Body u n v := by
  rcases (add_nonneg px py).eq_or_lt with e|e
  · have z : v=O := by cases v;exact congrArg₂ P.mk (by linarith) (by linarith)
    exact z.symm ▸ ho
  have c := chord ha hb (div_nonneg px e.le) (div_nonneg py e.le)
    (show v.x/(v.x+v.y)+v.y/(v.x+v.y)=1 by field_simp)
  have eq : mixP O ⟨v.x/(v.x+v.y),v.y/(v.x+v.y)⟩ (v.x+v.y)=v := by
    simp only [mixP,O,mul_zero,zero_add,mul_div_cancel₀ _ e.ne']
  exact eq ▸ Body.blend ho c (v.x+v.y) e.le h

theorem Data.points (s : Data u m k) :
    Body u (m+k) a ∧ Body u (m+k) b ∧
    Body (hull u m) (m+2) a ∧ Body (hull u m) (m+2) b ∧ Body (hull u m) (m+2) O := by
  refine ⟨s.first ▸ Body.vertex 0 (by omega),s.contact ▸ Body.vertex m (by omega),?_,?_,?_⟩
  · simpa only [hull,if_pos (Nat.zero_le m),s.first] using
      (Body.vertex (u:=hull u m) (n:=m+2) 0 (by omega))
  · simpa only [hull,if_pos le_rfl,s.contact] using
      (Body.vertex (u:=hull u m) (n:=m+2) m (by omega))
  · simpa [hull] using (Body.vertex (u:=hull u m) (n:=m+2) (m+1) (by omega))

theorem Data.subset (s : Data u m k) (g : Body u (m+k) v) :
    Body (hull u m) (m+2) v := by
  induction g with
  | vertex i hi =>
    by_cases e : i≤m
    · simpa [hull,e] using (Body.vertex (u:=hull u m) (n:=m+2) i (by omega))
    obtain ⟨_,_,p,q,h⟩ := s.points
    exact triangle p q h (s.quad i hi).1 (s.quad i hi).2 (sub_nonpos.mp (s.low i (by omega) hi))
  | blend _ _ t a b x y => exact .blend x y t a b

theorem radialMix {x y : P} (hx : Body u n x) (hy : Body u n y)
    {l r t : ℝ} (a : 0≤l) (b : l≤1) (c : 0≤r) (d : r≤1) (e : 0≤t) (f : t≤1) :
    ∃ w, Body u n w ∧ ∃ q, 0≤q ∧ q≤1 ∧ mixP (dil l x) (dil r y) t = dil q w := by
  let q := (1-t)*l+t*r
  have g := mul_nonneg (sub_nonneg.mpr f) a
  have h := mul_nonneg e c
  have hi : q≤1 := by unfold q;nlinarith
  rcases (show 0≤q from add_nonneg g h).eq_or_lt with z|z
  · refine ⟨x,hx,0,le_rfl,zero_le_one,?_⟩
    unfold q at z
    have i : (1-t)*l=0 := by linarith
    have j : t*r=0 := by linarith
    simp only [mixP,dil,← mul_assoc,i,j,zero_mul,zero_add]
  refine ⟨_,Body.blend hx hy (t*r/q) (div_nonneg h z.le) ((div_le_iff₀ z).mpr
    (by unfold q;linarith only [g])),q,z.le,hi,?_⟩
  simp only [mixP,dil,P.mk.injEq]
  constructor <;> field_simp <;> unfold q <;> ring

theorem Data.ray (s : Data u m k) (g : Body (hull u m) (m+2) v) :
    ∃ w, Body u (m+k) w ∧ ∃ q, 0≤q ∧ q≤1 ∧ v=dil q w := by
  induction g with
  | vertex i hi =>
    unfold hull
    split
    · rename_i h
      exact ⟨u i,.vertex i (by omega),1,zero_le_one,le_rfl,by simp [dil]⟩
    split
    · exact ⟨a,s.points.1,0,le_rfl,zero_le_one,by simp [dil,O]⟩
    exact ⟨a,s.points.1,1,zero_le_one,le_rfl,by simp [dil]⟩
  | blend _ _ t a b x y =>
    obtain ⟨p,h,l,d,e,rfl⟩ := x
    obtain ⟨w,g,r,k,j,rfl⟩ := y
    exact radialMix h g d e k j a b

theorem Data.quadrant (s : Data u m k) (g : Body u (m+k) v) :
    0 ≤ v.x ∧ 0 ≤ v.y := by
  induction g with
  | vertex i hi => exact s.quad _ hi
  | blend _ _ t a b x y =>
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr b) x.1) (mul_nonneg a y.1),
      add_nonneg (mul_nonneg (sub_nonneg.mpr b) x.2) (mul_nonneg a y.2)⟩

theorem Data.rearEq (s : Data u m k) (g : 1≤v.x+v.y) :
    Body (hull u m) (m+2) v ↔ Body u (m+k) v := by
  refine ⟨?_,s.subset⟩
  intro e
  obtain ⟨w,h,q,l,d,rfl⟩ := s.ray e
  obtain ⟨x,y⟩ := s.quadrant h
  simp only [dil] at g
  let H := w.x+w.y
  have z : 1≤H := by unfold H;nlinarith
  rcases z.eq_or_lt with a|a
  · have f : q=1 := by unfold H at a;nlinarith
    simpa [f,dil] using h
  have t : 0<H := by linarith
  have c := chord s.points.1 s.points.2.1 (div_nonneg x t.le) (div_nonneg y t.le)
    (show w.x/H+w.y/H=1 by field_simp;unfold H;rfl)
  have p : 0<H-1 := by linarith
  have k : 1≤q*H := by unfold H;linarith only [g]
  let v := (q*H-1)/(H-1)
  have eq : dil q w=mixP ⟨w.x/H,w.y/H⟩ w v := by
    simp only [mixP,dil,v,P.mk.injEq]
    constructor <;> field_simp <;> ring
  rw [eq]
  exact .blend c h v (div_nonneg (sub_nonneg.mpr k) p.le)
    ((div_le_iff₀ p).mpr (by nlinarith))

theorem Data.after (s : Data u m k) {t : ℝ} (h : 1≤t) :
    width (hull u m) (m+2) t=width u (m+k) t := by
  have eq : slice (hull u m) (m+2) t=slice u (m+k) t := by
    ext x
    refine ⟨?_,fun g => s.subset g⟩
    intro g
    have a : 0 ≤ x := by
      obtain ⟨w,c,q,l,_,e⟩ := s.ray (show Body _ _ ⟨x,t⟩ from g)
      have f : x = q*w.x := congrArg P.x e
      rw [f];exact mul_nonneg l (s.quadrant c).1
    exact (s.rearEq (v:=⟨x,t⟩) (by dsimp;linarith)).mp g
  rw [width,width,eq]

end
end Chord

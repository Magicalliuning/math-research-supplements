import Gate
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def sectors4 : List Band := [band41,band42]
def sectors5 : List Band := [band50,band51,band52,band53,band54,band55,band56,band57,band58]

theorem reject4 (h : ∀ B ∈ sectors4, Gate 5 t4 B)
    (W Q : Op) (a : Shape) (L : ℝ) (hs : ShapeOK a) (hp : Angular 5 W Q a L)
    (ht : 1+t4⁻¹ < (W*Q).trace.re) (r : Req R4 (purity W) L) : False := by
  have hl := level4 r
  have hu := critical_lt hs hp upper4 ht
  have ht' := r.hi
  rcases le_total L (94/100) with e|e
  · apply h band41 (by decide) W Q a L hs hp ht
    norm_num [window,band41,den,stepP]
    exact ⟨by linarith only [hl], by linarith only [e],ht'⟩
  · apply h band42 (by decide) W Q a L hs hp ht
    norm_num [window,band42,den,stepP]
    exact ⟨by linarith only [e], by linarith only [hu],ht'⟩

theorem reject5 (h : ∀ B ∈ sectors5, Gate 4 t5 B)
    (W Q : Op) (a : Shape) (L : ℝ) (hs : ShapeOK a) (hp : Angular 4 W Q a L)
    (ht : 1+t5⁻¹ < (W*Q).trace.re) (r : Req R5 (purity W) L) : False := by
  have hfirst := level50 r
  have hu := critical_lt hs hp upper5 ht
  rcases le_total L (780/1000) with hhi|hl50
  · have hy : purity W ≤ 755/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level51 r e.le)
    apply h band50 (by decide) W Q a L hs hp ht
    norm_num [window,band50,den,stepP]
    exact ⟨by linarith only [hfirst],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (795/1000) with hhi|hl51
  · have hy : purity W ≤ 788/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level52 r e.le)
    apply h band51 (by decide) W Q a L hs hp ht
    norm_num [window,band51,den,stepP]
    exact ⟨by linarith only [hl50],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (801/1000) with hhi|hl52
  · have hy : purity W ≤ 806/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level53 r e.le)
    apply h band52 (by decide) W Q a L hs hp ht
    norm_num [window,band52,den,stepP]
    exact ⟨by linarith only [hl51],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (805/1000) with hhi|hl53
  · have hy : purity W ≤ 821/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level54 r e.le)
    apply h band53 (by decide) W Q a L hs hp ht
    norm_num [window,band53,den,stepP]
    exact ⟨by linarith only [hl52],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (808/1000) with hhi|hl54
  · have hy : purity W ≤ 835/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level55 r e.le)
    apply h band54 (by decide) W Q a L hs hp ht
    norm_num [window,band54,den,stepP]
    exact ⟨by linarith only [hl53],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (811/1000) with hhi|hl55
  · have hy : purity W ≤ 847/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level56 r e.le)
    apply h band55 (by decide) W Q a L hs hp ht
    norm_num [window,band55,den,stepP]
    exact ⟨by linarith only [hl54],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (813/1000) with hhi|hl56
  · have hy : purity W ≤ 854/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level57 r e.le)
    apply h band56 (by decide) W Q a L hs hp ht
    norm_num [window,band56,den,stepP]
    exact ⟨by linarith only [hl55],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (920/1000) with hhi|hl57
  · have hy : purity W ≤ 1000/1000 := by norm_num; exact r.hi
    apply h band57 (by decide) W Q a L hs hp ht
    norm_num [window,band57,den,stepP]
    exact ⟨by linarith only [hl56],by linarith only [hhi],by linarith only [hy]⟩
  apply h band58 (by decide) W Q a L hs hp ht
  norm_num [window,band58,den,stepP]
  exact ⟨by linarith only [hl57],by linarith only [hu],by linarith only [r.hi]⟩

theorem reduce4 (h : ∀ B ∈ sectors4, Gate 5 t4 B) : AllSep 4 t4 := by
  apply duality (m:=5) (by decide) (by linarith [t4_pos])
  by_contra e
  obtain ⟨W,Q,U,φ,s,hm,hc,hs,ht,ha⟩ := max_to_edge (Or.inr rfl) anchor4 e
  obtain ⟨A,B,a,hp,hq,he,h2⟩ := standardize hm hc hs ha
  have hh : 178077/100000 < (W*Q).trace.re := by simpa [price,cash] using ha
  exact reject4 h A B a _ hp hq (ht.trans_eq he.symm) (by rw [h2]; exact req4 hm hs hh.le)

theorem reduce5 (h : ∀ B ∈ sectors5, Gate 4 t5 B) : AllSep 5 t5 := by
  apply duality (m:=4) (by decide) (by linarith [t5_pos])
  by_contra e
  obtain ⟨W,Q,U,φ,s,hm,hc,hs,ht,ha⟩ := max_to_edge (Or.inl rfl) anchor5 e
  obtain ⟨A,B,a,hp,hq,he,h2⟩ := standardize hm hc hs ha
  have hh : 317/200 < (W*Q).trace.re := by norm_num [price,cash] at ha; exact ha
  exact reject5 h A B a _ hp hq (ht.trans_eq he.symm) (by rw [h2]; exact req5 hm hs hh.le)

end
end Wave.Edge

#print axioms Wave.Edge.reduce4
#print axioms Wave.Edge.reduce5

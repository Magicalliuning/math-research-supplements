import Gap
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

theorem level4 {T L : ℝ} (h : Req R4 T L) : 82/100 < L := by
  refine spectral_gap good4 h (by norm_num) (base R4) 1 0 ?_ h.lo h.hi le_rfl (Or.inl rfl) ?_ ?_ <;>
    norm_num [Cert,baseGap,R4,base]

theorem portions {T L s q : ℝ} (h : Req R5 T L) (hq : 1/2 ≤ q)
    (hs : s ≤ T) (hb : base R5 ≤ s) (hp : s < 21/25)
    (h0 : Cert R5 q 1 s) (h1 : Cert R5 q 1 (21/25)) (h2 : Cert R5 q 0 1) : q < L := by
  rcases le_total T (21/25) with he|he
  · exact spectral_gap good5 h hq s (21/25) 1 hp hs he hb (Or.inr rfl) h0 h1
  · apply spectral_gap good5 h hq (21/25) 1 0 (by norm_num) he h.hi (hb.trans hp.le) (Or.inl rfl) _ h2
    have eh : baseGap R5 q 0 (21/25) = baseGap R5 q 1 (21/25) := by
      unfold baseGap
      norm_num [R5]
    rwa [Cert,eh]

theorem level50 {T L : ℝ} (h : Req R5 T L) : 750/1000 < L := by
  refine portions h (by norm_num) h.lo le_rfl ?_ ?_ ?_ ?_ <;>
    norm_num [Cert,baseGap,base,R5]

theorem level51 {T L : ℝ} (h : Req R5 T L) (ht : 755/1000 ≤ T) : 780/1000 < L := by
  refine portions h (by norm_num) ht ?_ ?_ ?_ ?_ ?_ <;> norm_num [Cert,baseGap,base,R5]

theorem level52 {T L : ℝ} (h : Req R5 T L) (ht : 788/1000 ≤ T) : 795/1000 < L := by
  refine portions h (by norm_num) ht ?_ ?_ ?_ ?_ ?_ <;> norm_num [Cert,baseGap,base,R5]

theorem level53 {T L : ℝ} (h : Req R5 T L) (ht : 806/1000 ≤ T) : 801/1000 < L := by
  refine portions h (by norm_num) ht ?_ ?_ ?_ ?_ ?_ <;> norm_num [Cert,baseGap,base,R5]

theorem level54 {T L : ℝ} (h : Req R5 T L) (ht : 821/1000 ≤ T) : 805/1000 < L := by
  refine portions h (by norm_num) ht ?_ ?_ ?_ ?_ ?_ <;> norm_num [Cert,baseGap,base,R5]

theorem level55 {T L : ℝ} (h : Req R5 T L) (ht : 835/1000 ≤ T) : 808/1000 < L := by
  refine portions h (by norm_num) ht ?_ ?_ ?_ ?_ ?_ <;> norm_num [Cert,baseGap,base,R5]

theorem level56 {T L : ℝ} (h : Req R5 T L) (ht : 847/1000 ≤ T) : 811/1000 < L := by
  refine spectral_gap good5 h (by norm_num) (847/1000) 1 0 (by norm_num) ht h.hi ?_ (Or.inl rfl) ?_ ?_ <;>
    norm_num [Cert,baseGap,base,R5]

theorem level57 {T L : ℝ} (h : Req R5 T L) (ht : 854/1000 ≤ T) : 813/1000 < L := by
  refine spectral_gap good5 h (by norm_num) (854/1000) 1 0 (by norm_num) ht h.hi ?_ (Or.inl rfl) ?_ ?_ <;>
    norm_num [Cert,baseGap,base,R5]

end
end Wave.Mom

#print axioms Wave.Mom.level4
#print axioms Wave.Mom.level50
#print axioms Wave.Mom.level57

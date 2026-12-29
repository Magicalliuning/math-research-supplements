import RecordEight
import CompleteStep

namespace DelacorteRadialBound.Eight

theorem exact_inherited : IsGreatest {t : ℤ | ∃ q : Layout, inherited q ∧ objective q = t} 550468 := by
  refine ⟨⟨record,included58 record attained_frame,record_objective⟩,?_⟩
  rintro _ ⟨q,⟨a,b,c,d,e,f⟩,rfl⟩
  exact upper q a b c d e f

theorem exact_site : IsGreatest {t : ℕ | ∃ q : Layout, inherited q ∧
    OMA.S_oeis_a261177.val 8 (fun s => ((physical q).symm s).val+1) = t} 137617 := by
  refine ⟨⟨record,included58 record attained_frame,record_site⟩,?_⟩
  rintro _ ⟨q,⟨a,b,c,d,e,f⟩,rfl⟩
  have h := upper q a b c d e f
  rw [score_eq] at h
  change siteScore (physical q) ≤ _
  rw [unordered];omega

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.exact_site
#print axioms DelacorteRadialBound.Eight.exact_inherited
#print axioms DelacorteRadialBound.Eight.exact_site

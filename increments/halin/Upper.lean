import Certificates

namespace Halin
abbrev Template := Paint × (I → C)
def Covers (t : Tree) (m : List Template) :=
  ∀ e : Input, ∃ a ∈ m, Use t a.1 a.2 e
def menu : List Template := [(fA,base),(fB,base)]

/-- One incidence query suffices to choose between the two templates. -/
theorem select (e : Input) :
    (¬ e.ext.has e.c (e.ext.p 2) (e.c 1) → Use Six fA base e) ∧
    (e.ext.has e.c (e.ext.p 2) (e.c 1) → Use Six fB base e) := by
  obtain ⟨σ,eq⟩ := align _ e.inj
  constructor
  · intro h
    refine ⟨σ,eq,transfer profileA e σ eq ?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact h
  · intro h
    refine ⟨σ,eq,transfer profileB e σ eq ?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact e.split.2.2.2 2 1 (by decide) h

theorem two_cover : Covers Six menu := by
  intro e
  by_cases h : e.ext.has e.c (e.ext.p 2) (e.c 1)
  · exact ⟨(fB,base),by simp [menu],(select e).2 h⟩
  · exact ⟨(fA,base),by simp [menu],(select e).1 h⟩

theorem Covers.adaptive {t m} (h : Covers t m) : Adaptive t := by
  intro e
  obtain ⟨_,_,_,_,w⟩ := h e
  exact ⟨_,w⟩
theorem six_yes : Adaptive Six := two_cover.adaptive

def reps := [tSone,tStwo,tSthree]
def seven := reps ++ reps.map Tree.reflect
theorem seven_yes {t} (h : t ∈ seven) : One t := by
  have eq : seven = [tSone,tStwo,tSthree,tRone,tRtwo,tRthree] := by decide
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,strict_fixed strictSone⟩
  · exact ⟨_,_,strict_fixed strictStwo⟩
  · exact ⟨_,_,strict_fixed strictSthree⟩
  · exact ⟨_,_,strict_fixed strictRone⟩
  · exact ⟨_,_,strict_fixed strictRtwo⟩
  · exact ⟨_,_,strict_fixed strictRthree⟩

end Halin
#print axioms Halin.select
#print axioms Halin.six_yes
#print axioms Halin.seven_yes
#print axioms Halin.pressureEzero
#print axioms Halin.openEone
#print axioms Halin.openEtwo
#print axioms Halin.openEthree

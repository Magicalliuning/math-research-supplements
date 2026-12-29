import Variation

/-!
# The core of a large second exchange forces a missing triple in the first pair
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
  {F G : Finset (Finset α)} {x y z w c : α} {t : ℕ}

omit [Fintype α] in
theorem second_supported (hac : IsAC F) :
    usedPoints (fourRows F x y z w) ⊆ usedPoints F := by
  intro i hi
  obtain ⟨A,ha,hia⟩ := mem_used.mp hi
  exact four_supported hac ha hia

theorem grid_hole (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hq : 3*t+5 ≤ (usedPoints F).card)
    (hg : G ⊆ fourRows F x y z w) (hc : ∀ A ∈ G, c ∈ A)
    (hbig : 2*(7*t+4)+4 ≤ G.card) : Hole F x y c := by
  classical
  let D := twins x y F
  have hd := twins_ac h.ac x y
  have hv : D.vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hv' (u v : α) : (twins u v D).vcDim ≤ 1 := double_vc (project_vc hv u) v
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨hzA,_,hza,_,_⟩ := (twins_iff hd).mp (hg ha)
  have hca := hc A ha
  have hcz : c ≠ z := fun e => hzA (e ▸ hca)
  have hco : z ∈ nbr c D := mem_nbr.mpr
    ⟨hcz.symm,_,hza,mem_insert_of_mem hca,mem_insert_self _ _⟩
  obtain ⟨hxa,hya,_,_⟩ := twins_lift h.ac hza
  have hci : c ∈ insert z A := mem_insert_of_mem hca
  have hcx : c ≠ x := fun e => hxa (e ▸ hci)
  have hcy : c ≠ y := fun e => hya (e ▸ hci)
  have hcu := four_supported h.ac (hg ha) hca
  have hcr := pair_rest_iff.mpr ⟨hcu,hcx,hcy⟩
  have hdep := direct_second_depth h ht hx hy hxy hq hcr hco
  have hgs : usedPoints G ⊆ usedPoints F := by
    intro i hi
    obtain ⟨R,hr,hiR⟩ := mem_used.mp hi
    exact four_supported h.ac (hg hr) hiR
  have hvg : G.vcDim ≤ 1 := subfamily_vc (hv' z w) hg
  intro hfail
  obtain ⟨v,hvu,hvx,hvc,hmiss⟩ := all_pairs_miss h.nonempty h.ac h.vc h.large
    h.bad h.not_layer _ hx _ hcu hcx.symm
  have hvy : v ≠ y := by
    intro he
    subst v
    exact hmiss.end_swap hfail
  have hvr := pair_rest_iff.mpr ⟨hvu,hvx,hvy⟩
  have hforbid (B : Finset α) (hb : B ∈ D) (hvb : v ∈ B) : c ∉ B := by
    intro hcb
    exact hmiss ⟨_,(twins_lift h.ac hb).2.2.1,mem_insert_self _ _,
      mem_insert_of_mem hcb,mem_insert_of_mem hvb⟩
  have hex : ∃ u ∈ nbr v D, ∀ B ∈ twins v u D, z ∉ insert v B := by
    by_cases hnv : z ∈ nbr v D
    · exact ⟨z,hnv,fun B hb => by
        have hn := (mem_nbr.mp hnv).1
        have hb' := (twins_lift hd hb).2.1
        simp [hn,hb']⟩
    have hm := (direct_first_depth h ht hx hy hxy hq).2 v hvr
    have he := misses_degree hm
    have hr := rest_count hx hy hxy
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nbr v D).card by unfold D;omega)
    refine ⟨u,hu,?_⟩
    intro B hb hz'
    have hmem := (twins_lift hd hb).2.2.1
    have hnz : z ≠ v := by
      intro he'
      subst v
      exact hforbid _ hza (mem_insert_self _ _) hci
    exact hnv (mem_nbr.mpr ⟨hnz,_,hmem,mem_insert_self _ _,hz'⟩)
  obtain ⟨u,hu,hkill⟩ := hex
  have hdep' := direct_second_depth h ht hx hy hxy hq hvr hu
  obtain ⟨i,hi,h1,h2⟩ := simultaneous hvg (hv' c z) (hv' v u) hgs
    (second_supported h.ac) (second_supported h.ac) hdep hdep' hbig
  refine swap_forbidden hd hv hg hc hi h1 ?_
  intro p
  obtain ⟨B,hb,hbp⟩ := varying_value h2 p
  have hmem := (twins_lift hd hb).2.2.1
  obtain ⟨⟨C,hC,hiC⟩,_⟩ := varying_iff.mp h2
  have hin : i ≠ v := fun he => (twins_lift hd hC).1 (he ▸ hiC)
  exact ⟨_,hmem,hforbid _ hmem (mem_insert_self _ _),hkill B hb,by
    simpa only [mem_insert,hin,false_or] using hbp⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.grid_hole

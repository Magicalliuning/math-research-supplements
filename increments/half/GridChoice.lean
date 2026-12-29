import GridBounds

/-! An exponentially small interval of reliabilities containing a fixed-size
family realizing an arbitrary block of low binary digits. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {m s a b k : ℕ}

theorem simultaneous (ha : a=2^s) (hs : 4 ≤ s) (hb : 2*s ≤ b) (hn : a*b=8*m)
    (y : ℝ) (hy : 1/3 < y) (hy' : y ≤ 3/4) :
    ∃ (k : ℕ) (T : Fans (a*b) k), k ≤ 4*m+12 ∧
      (∀ D : Finset (Fin (a*b)), D.card=a →
        s ≤ (host (extend T D)).minDegree ∧
        y-step (m+6) ≤ rel (host (extend T D)) ∧ rel (host (extend T D)) < y+step (m+6)) ∧
      ∀ z : ℤ, ∃ D : Finset (Fin (a*b)), D.card=a ∧
        (connectingCount (host (extend T D)):ℤ) ≡
          (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  obtain ⟨ha0,ham,hbm,hsa,hcap⟩ := dimensions ha hs hb hn
  have ho : 2 ∣ a := by rw [ha];exact dvd_pow_self _ (by omega)
  let r : Fin (a*b) := ⟨0,by omega⟩
  obtain ⟨k,d,hk,hd,hlo,hhi⟩ := target hs (hsa.trans ham) (show 2 ≤ a by omega) y hy hy'
  have select (i : Fin k) : ∃ S : Finset (Fin (a*b)), S.card=d i.val ∧
      Odd (weight (Setoid.ker (grid a b)) S) := by
    obtain ⟨h₁,h₂⟩ := hd i.val i.isLt
    exact flexible_fan (grid_wide a b) (by omega) ho (by omega) (by omega) (h₂.trans hcap)
  choose T ht hu using select
  refine ⟨k,T,by omega,?_,free_last r (grid_wide a b) ha hs hb T hu⟩
  intro D hD
  have hh := uniform r (extend T D)
  dsimp only at hh
  rw [value ht hD] at hh
  refine ⟨min_degree r _ (by omega) ?_,?_,hh.2.trans_lt hhi⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [extend,Fin.cons_zero,hD] using hsa
    simpa only [extend,Fin.cons_succ,ht] using (hd j.val j.isLt).1
  exact le_trans (sub_le_sub hlo (error (by omega) hn hbm)) hh.1

theorem fixed_family (ha : a=2^s) (hs : 4 ≤ s) (hb : 2*s ≤ b) (hn : a*b=8*m)
    (y : ℝ) (hy : 1/3 < y) (hy' : y ≤ 3/4) :
    ∃ (n : ℕ) (G : ℤ → SimpleGraph (Fin n)), 8*m < n ∧ n ≤ 12*m+13 ∧
      ∀ z, (G z).edgeSet.ncard=(G 0).edgeSet.ncard ∧
        s ≤ (G z).minDegree ∧ y-step (m+6) ≤ rel (G z) ∧ rel (G z) < y+step (m+6) ∧
        (connectingCount (G z):ℤ) ≡ (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  obtain ⟨k,T,hk,ht,hz⟩ := simultaneous ha hs hb hn y hy hy'
  choose D hd hu using hz
  refine ⟨a*b+(k+1),fun z => host (extend T (D z)),by omega,by omega,?_⟩
  intro z
  obtain ⟨h1,h2,h3⟩ := ht _ (hd z)
  exact ⟨same_edges _ _ ((hd z).trans (hd 0).symm),h1,h2,h3,hu z⟩

theorem near_half (s : ℕ) (hs : 4 ≤ s) :
    ∃ (m n : ℕ) (G : ℤ → SimpleGraph (Fin n)), 8*m = 2^s*(2*s) ∧
      8*m < n ∧ n ≤ 12*m+13 ∧
      ∀ z, (G z).edgeSet.ncard=(G 0).edgeSet.ncard ∧
        s ≤ (G z).minDegree ∧ 1/2-step (m+6) ≤ rel (G z) ∧ rel (G z) < 1/2+step (m+6) ∧
        (connectingCount (G z):ℤ) ≡ (2:ℤ)^(2^s-1-s) * z [ZMOD (2:ℤ)^(2^s-1)] := by
  have hd : 8 ∣ (2:ℕ)^s := Nat.pow_dvd_pow 2 (show 3 ≤ s by omega)
  obtain ⟨m,hm⟩ := dvd_mul_of_dvd_left hd (2*s)
  obtain ⟨n,G,h1,h2,h3⟩ :=
    fixed_family rfl hs (le_refl (2*s)) hm (1/2) (by norm_num) (by norm_num)
  exact ⟨m,n,G,hm.symm,h1,h2,h3⟩

#check near_half
#print axioms simultaneous
#print axioms fixed_family
#print axioms near_half
end OMA.S_half_connected_spanning_subgraphs.Multi

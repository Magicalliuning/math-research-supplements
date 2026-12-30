import ScreenPair

/-! Sum the contributions of all ordered pairs in one selected cell.
Each of the six unordered pairs is counted twice. -/
open V13.Partition
open scoped Classical
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r i j k : ι}
  {p : ι → Plan} {v : ι → E}

theorem restrictSum (p u : ι → Plan) (b : ℝ) (s : Finset ι) :
    (∑ i, ∑ j, piece p u b s i j) = ∑ i ∈ s, ∑ j ∈ s, piece p u b s i j := by
  symm
  calc
    _ = ∑ i ∈ s, ∑ j, piece p u b s i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ out
      simp [piece,out]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ out
      simp [piece,out]

omit [Fintype ι] in
theorem pieceEdge {s : Finset ι} {i j k l : ι}
    (e : s={i,j,k,l}) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (p u : ι → Plan) (b : ℝ) :
    piece p u b s i j = edge b (p i) (p j) (p k) (p l) (u i) (u j) := by
  have m : i ∈ s ∧ j ∈ s ∧ i ≠ j := by simp [e,ij]
  rw [piece,if_pos m,e,Finset.erase_insert (by simp [ij,ik,il]),
    Finset.erase_insert (by simp [jk,jl]),Finset.prod_pair kl,edge]

theorem tetraSum (ok : proper p) (origin : p r=0)
    (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : ι → Plan) (b : ℝ) :
    (∑ m, ∑ n, piece p u b {r,i,j,k} m n) = 2*((p i).1+(p j).1+(p k).1-4*b) := by
  let S : Finset ι := {r,i,j,k}
  have e {a c d f : ι} (eq : S={a,c,d,f}) (ac : a ≠ c) (ad : a ≠ d) (af : a ≠ f)
      (cd : c ≠ d) (cf : c ≠ f) (df : d ≠ f) :
      piece p u b S a c + piece p u b S c a =
        2*edge b (p a) (p c) (p d) (p f) (u a) (u c) := by
    have back : S={c,a,d,f} := by rw [eq,Finset.insert_comm]
    rw [pieceEdge eq ac ad af cd cf df,pieceEdge back ac.symm cd cf ad af df,
      edgeSwap b (p a) (p c)]
    ring
  have e1 := e rfl ri rj rk ij ik jk
  have e2 := e (show S={r,j,k,i} by ext; simp only [S,Finset.mem_insert,Finset.mem_singleton];tauto)
    rj rk ri jk ij.symm ik.symm
  have e3 := e (show S={r,k,i,j} by ext; simp only [S,Finset.mem_insert,Finset.mem_singleton];tauto)
    rk ri rj ik.symm jk.symm ij
  have e4 := e (show S={i,j,r,k} by ext; simp only [S,Finset.mem_insert,Finset.mem_singleton];tauto)
    ij ri.symm ik rj.symm jk rk
  have e5 := e (show S={j,k,r,i} by ext; simp only [S,Finset.mem_insert,Finset.mem_singleton];tauto)
    jk rj.symm ij.symm rk.symm ik.symm ri
  have e6 := e (show S={k,i,r,j} by ext; simp only [S,Finset.mem_insert,Finset.mem_singleton];tauto)
    ik.symm rk.symm jk.symm ri.symm ij rj
  rw [origin] at e1 e2 e3 e4 e5 e6
  have nz (c d : ι) (h : c ≠ d) (hc : r ≠ c) (hd : r ≠ d) : cross (p c) (p d) ≠ 0 := by
    have q := ok r c d hc hd.symm h.symm
    rwa [origin,areaZero] at q
  have ident := identity b (p i) (p j) (p k) (u r) (u i) (u j) (u k)
    (nz _ _ jk rj rk) (nz _ _ ik.symm rk ri) (nz _ _ ij ri rj)
    (ok i j k ij ik.symm jk.symm)
  have self (a) : piece p u b S a a=0 := by simp [piece]
  rw [restrictSum]
  simp only [Finset.sum_insert (show r ∉ ({i,j,k} : Finset ι) by simp [ri,rj,rk]),
    Finset.sum_insert (show i ∉ ({j,k} : Finset ι) by simp [ij,ik]),
    Finset.sum_insert (show j ∉ ({k} : Finset ι) by simp [jk]),Finset.sum_singleton]
  unfold S at *
  linarith only [e1,e2,e3,e4,e5,e6,self r,self i,self j,self k,ident]

theorem atCell {x y : Form} (o : v r = 0) (good : proper (projected x y v))
    (u : ι → Plan) (b : ℝ) (t : Cell v r) :
    (∑ m, ∑ n, piece (projected x y v) u b (nodes t) m n) =
      2*(x (cornerSum v t.val)-4*b) := by
  have q (i : Fin 3) : r ≠ leg t.val i :=
    (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem (t.val.val.erase r)
      (show (t.val.val.erase r).card=3 by
        rw [Finset.card_erase_of_mem t.val.property.1,t.val.property.2]) i)).1.symm
  have root : projected x y v r=0 := by simp [projected,image,o]
  rw [nodes,legSet,cornerSum,map_add,map_add]
  exact tetraSum good root (q 0) (q 1) (q 2)
    ((leg t.val).injective.ne (by decide)) ((leg t.val).injective.ne (by decide))
    ((leg t.val).injective.ne (by decide)) u b

end V13.Screen
#print axioms V13.Screen.tetraSum
#print axioms V13.Screen.atCell

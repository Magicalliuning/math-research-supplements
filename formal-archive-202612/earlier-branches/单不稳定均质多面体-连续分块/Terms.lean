import Digits
namespace Block

structure Pack where
  n : ℤ
  w : ℕ

def C (k : ℤ) : Pack := ⟨k,k.natAbs⟩
def var (i : ℕ) : Pack := ⟨((B^i:ℕ) : ℤ),1⟩
instance : Add Pack := ⟨fun a b => ⟨a.n+b.n,a.w+b.w⟩⟩
instance : Neg Pack := ⟨fun a => ⟨-a.n,a.w⟩⟩
instance : Sub Pack := ⟨fun a b => a + -b⟩
instance : Mul Pack := ⟨fun a b => ⟨a.n*b.n,a.w*b.w⟩⟩

abbrev Term := Idx × ℤ
def block (a : Term) : ℤ := a.2 * (B:ℤ)^loc a.1
def weight (a : Term) := a.2.natAbs
def product (a b : Term) : Term := (a.1+b.1,a.2*b.2)
def conv (l r : List Term) := l.flatMap fun a => r.map (product a)

theorem mult {R : Type} [Semiring R] (f : Term → R)
    (h : ∀ a b, f (product a b) = f a * f b) (l r : List Term) :
    ((conv l r).map f).sum = (l.map f).sum * (r.map f).sum := by
  induction l with
  | nil => simp [conv]
  | cons a l ih =>
    have e : ((r.map (product a)).map f).sum = f a * (r.map f).sum := by
      clear ih
      induction r with
      | nil => simp
      | cons b r u => simp only [List.map_cons,List.sum_cons,h,mul_add]; rw [u]
    rw [show conv (a::l) r = r.map (product a) ++ conv l r by rfl,
      List.map_append,List.sum_append,e,ih,List.map_cons,List.sum_cons,add_mul]

noncomputable section

def ev (x : Input) (a : Term) := (a.2:ℝ) * val x a.1
def Valid (x : Input) (d : ℕ) (p : Pack) (v : ℝ) : Prop :=
  ∃ l : List Term, (∀ a ∈ l, deg a.1 ≤ d) ∧ (l.map block).sum = p.n ∧
    (l.map weight).sum = p.w ∧ (l.map (ev x)).sum = v

variable {x : Input} {d e : ℕ} {p q : Pack} {v u : ℝ}

theorem con (k : ℤ) : Valid x 0 (C k) k := by
  refine ⟨[((0,0,0,0,0),k)],?_⟩
  simp [C,deg,block,loc,weight,ev,val]

theorem inp (x : Input) :
    Valid x 1 (var 1) x.a ∧ Valid x 1 (var 17) x.b ∧
    Valid x 1 (var 70) x.c ∧ Valid x 1 (var 95) x.d ∧ Valid x 1 (var 100) x.e := by
  have m (i : Idx) (h : deg i = 1) : Valid x 1 (var (loc i)) (val x i) := by
    refine ⟨[(i,1)],?_⟩
    simp [var,h,block,weight,ev]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [loc,val] using m (1,0,0,0,0) rfl
  · simpa [loc,val] using m (0,1,0,0,0) rfl
  · simpa [loc,val] using m (0,0,1,0,0) rfl
  · simpa [loc,val] using m (0,0,0,1,0) rfl
  · simpa [loc,val] using m (0,0,0,0,1) rfl

theorem Valid.up (a : Valid x d p v) (h : d ≤ e) : Valid x e p v := by
  obtain ⟨l,g,t⟩ := a
  exact ⟨l,fun b f => (g b f).trans h,t⟩

theorem Valid.plus (a : Valid x d p v) (b : Valid x d q u) : Valid x d (p+q) (v+u) := by
  obtain ⟨l,g,h,i,j⟩ := a
  obtain ⟨r,k,m,n,o⟩ := b
  refine ⟨l++r,fun t ht => (List.mem_append.mp ht).elim (g t) (k t),?_⟩
  simp only [List.map_append,List.sum_append,h,i,j,m,n,o]
  exact ⟨rfl,rfl,trivial⟩

theorem Valid.times (a : Valid x d p v) (b : Valid x e q u) :
    Valid x (d+e) (p*q) (v*u) := by
  obtain ⟨l,g,h,i,j⟩ := a
  obtain ⟨r,k,m,n,o⟩ := b
  refine ⟨conv l r,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hc,rfl⟩ := List.mem_map.mp hb
    have eq : deg (product a b).1 = deg a.1 + deg b.1 := by
      simp only [deg,product,Prod.fst_add,Prod.snd_add];omega
    rw [eq]; exact Nat.add_le_add (g _ ha) (k _ hc)
  · have w (a b : Term) : block (product a b) = block a * block b := by
      have ll : loc (product a b).1 = loc a.1 + loc b.1 := by
        simp only [loc,product,Prod.fst_add,Prod.snd_add];omega
      rw [block,ll,pow_add];simp only [product,block];ring
    rw [mult block w,h,m];rfl
  · rw [mult weight (by intros;exact Int.natAbs_mul _ _),i,n];rfl
  · have w (a b : Term) : ev x (product a b) = ev x a * ev x b := by
      simp only [ev,val,product,Prod.fst_add,Prod.snd_add,pow_add,Int.cast_mul]; ring
    rw [mult _ w,j,o]

theorem Valid.neg (a : Valid x d p v) : Valid x d (-p) (-v) := by
  have t := a.times (con (-1))
  have h : p*C (-1) = -p := by
    change Pack.mk (p.n*(-1)) (p.w*1) = Pack.mk (-p.n) p.w
    simp
  simpa only [h,Nat.add_zero,Int.cast_neg,Int.cast_one,mul_neg_one] using t

theorem Valid.minus (a : Valid x d p v) (b : Valid x d q u) : Valid x d (p-q) (v-u) :=
  a.plus b.neg

end
end Block

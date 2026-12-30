import PathLink

namespace ForestWords
variable {V : Type} {m n o : V} {e : Edge V} {l w : List (Edge V)}

def bundle (e : Edge V) (m n o : V) (l : List (Edge V)) :=
  leg e m ++ (leg e n ++ (leg e o ++ l))

lemma twoPaths (hn : misses n l) (ho : misses o l)
    (wn : misses n w) (wo : misses o w) (no : n ≠ o)
    (xn : e.1 ≠ n) (yn : e.2 ≠ n) (xo : e.1 ≠ o) (yo : e.2 ≠ o)
    (ne : e.1 ≠ e.2) :
    score Eq (leg e n ++ (leg e o ++ l)) w = 9*score Eq l w + 6*score Eq l (e::w) := by
  rw [onePath (hn.leg (e := e) xn yn no.symm) wn xn yn ne,
    onePath ho wo xo yo ne,onePath ho (wo.cons xo yo) xo yo ne,repeated]
  omega

theorem bundleCount (hm : misses m l) (hn : misses n l) (ho : misses o l)
    (wm : misses m w) (wn : misses n w) (wo : misses o w)
    (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o)
    (xm : e.1 ≠ m) (ym : e.2 ≠ m) (xn : e.1 ≠ n) (yn : e.2 ≠ n)
    (xo : e.1 ≠ o) (yo : e.2 ≠ o) (ne : e.1 ≠ e.2) :
    score Eq (bundle e m n o l) w = 27 * score Eq (e::l) w := by
  unfold bundle
  rw [onePath ((hm.leg (e := e) xm ym mo.symm).leg (e := e) xm ym mn.symm) wm xm ym ne,
    twoPaths hn ho wn wo no xn yn xo yo ne,
    twoPaths hn ho (wn.cons xn yn) (wo.cons xo yo) no xn yn xo yo ne,
    repeated,optional eqEquiv]
  omega

lemma cleanLeg (h : clean l) (fresh : misses m l)
    (hx : e.1 ≠ m) (hy : e.2 ≠ m) (ne : e.1 ≠ e.2) :
    clean (leg e m ++ l) := by
  have miss (x : V) : s(x,m) ∉ l.map lab := by
    intro k
    obtain ⟨a,ha,q⟩ := List.mem_map.mp k
    rcases Sym2.eq_iff.mp q with ⟨_,r⟩|⟨r,_⟩
    · exact (fresh a ha).2 r
    · exact (fresh a ha).1 r
  constructor
  · intro a ha
    change a ∈ (e.1,m)::(m,e.2)::l at ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl|rfl|k
    · exact hx
    · exact hy.symm
    · exact h.1 _ k
  · have pair : s(e.1,m) ≠ s(m,e.2) := by simp [hx,ne]
    have miss' : s(m,e.2) ∉ l.map lab := by rw [Sym2.eq_swap]; exact miss _
    change (s(e.1,m) :: s(m,e.2) :: l.map lab).Nodup
    exact List.nodup_cons.mpr ⟨by simpa [pair] using miss e.1,List.nodup_cons.mpr ⟨miss',h.2⟩⟩

theorem cleanBundle (h : clean l) (hm : misses m l) (hn : misses n l) (ho : misses o l)
    (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o)
    (xm : e.1 ≠ m) (ym : e.2 ≠ m) (xn : e.1 ≠ n) (yn : e.2 ≠ n)
    (xo : e.1 ≠ o) (yo : e.2 ≠ o) (ne : e.1 ≠ e.2) :
    clean (bundle e m n o l) := by
  apply cleanLeg _ ((hm.leg (e := e) xm ym mo.symm).leg (e := e) xm ym mn.symm) xm ym ne
  apply cleanLeg _ (hn.leg (e := e) xn yn no.symm) xn yn ne
  exact cleanLeg h ho xo yo ne

end ForestWords

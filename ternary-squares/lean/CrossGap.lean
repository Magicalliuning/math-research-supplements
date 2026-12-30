import CrossLaw

namespace HalfRuns
namespace Cross

theorem off {t b i : ℕ} (hi : 2<i) (hn : i≠t+1) : head b i+one (t+1) i=0 := by
  unfold head one
  split_ifs <;> omega

theorem hit {t b : ℕ} (ht : 3≤t) : head b (t+1)+one (t+1) (t+1)=1 := by
  rw [head,if_neg (by omega),if_neg (by omega),one,if_pos rfl]

theorem corner {X t u s r b c i : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) (hi : i+u≤2*t) :
    (head b i+one (t+1) i+(head b (i+u)+one (t+1) (i+u)))%2 =
    (head c i+one (u+1) i+(head c (i+t)+one (u+1) (i+t)))%2 := by
  have h1 := h i (by omega)
  have h2 := h (i+u) hi
  have h3 := g i (by omega)
  have h4 := g (i+t) (by omega)
  rw [show i+t+u=i+u+t by omega] at h4
  omega

theorem separate {X t u s r b c : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) : t+2≤u := by
  by_contra! h1
  have h2 := corner h g ht hu (show 0+u≤2*t by omega)
  rw [zero_add u,zero_add t,show u=t+1 by omega,hit ht,off (i:=t) (t:=t+1) (by omega) (by omega)] at h2
  simp [head,one] at h2

theorem same_head {X t u s r b c : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) (hr : u<2*t) (hb : b≤1) (hc : c≤1) : b=c := by
  have h1 := corner h g ht hu (show 1+u≤2*t by omega)
  have he : head b 1+one (t+1) 1=b := by rw [one,if_neg (by omega),add_zero];rfl
  have hf : head c 1+one (u+1) 1=c := by rw [one,if_neg (by omega),add_zero];rfl
  rw [he,hf,off (t:=t) (i:=1+u) (by omega) (by omega),
    off (t:=u) (i:=1+t) (by omega) (by omega)] at h1
  omega

theorem gap {X t u s r b c : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) : 3*t≤2*u := by
  have h1 := separate h g ht hu
  by_contra! h2
  let i := u+1-t
  have hi : 2<i := by unfold i;omega
  have hj : i+t=u+1 := by unfold i;omega
  have h3 := corner h g ht hu (show i+u≤2*t by omega)
  rw [hj,hit (by omega : 3≤u),off (t:=t) hi (by omega),off (t:=u) hi (by omega),
    off (i:=i+u) (by omega) (by omega)] at h3
  omega

theorem not_twice {X t s r b c : ℕ} (h : Law t X s b) (g : Law (2*t) X r c)
    (ht : 3≤t) : False := by
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h (1+t) (by omega)
  have h4 := h (2+t) (by omega)
  have h5 := g 1 (by omega)
  have h6 := g 2 (by omega)
  rw [show 1+t+t=1+2*t by omega] at h3
  rw [show 2+t+t=2+2*t by omega] at h4
  have h7 : head b (1+t)+one (t+1) (1+t)=1 := by rw [add_comm 1 t,hit ht]
  rw [h7] at h3
  rw [off (by omega) (by omega)] at h4
  have he : ∀ a v i : ℕ, 3≤v → 0<i → i≤2 → head a i+one (v+1) i=a := by
    intro a v i hv hi hj
    rw [head,if_neg (by omega),if_pos hj,one,if_neg (by omega),add_zero]
  rw [he b t 1 ht (by decide) (by decide)] at h1
  rw [he b t 2 ht (by decide) (by decide)] at h2
  rw [he c (2*t) 1 (by omega) (by decide) (by decide)] at h5
  rw [he c (2*t) 2 (by omega) (by decide) (by decide)] at h6
  omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.off
#print axioms HalfRuns.Cross.hit
#print axioms HalfRuns.Cross.corner
#print axioms HalfRuns.Cross.separate
#print axioms HalfRuns.Cross.same_head
#print axioms HalfRuns.Cross.gap
#print axioms HalfRuns.Cross.not_twice

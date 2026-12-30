import Bundles
import Segments

/-!
Extending an interval matching by an arbitrary collection of columns.
At average one, positive lengths give disjoint cyclic permutations.
The two consecutive interval construction is based on @lania980's Lifts.md.
Written with OpenAI Codex.
-/
namespace DenewadePair

variable {m n k t u a j : ℕ} {W X Y : Bag}

theorem unitPath (X : Bag) (hp : ∀ x ∈ X, 0 < x) : Path X.sum 1 X := by
  induction X using Multiset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    simpa [pad_zero,nil] using fill 0 0
  | cons a X ih =>
    have ha : 1 ≤ a := hp a (by simp)
    have hb : Path a 1 {a} := by
      apply insertFixed ha
      rw [single,single]
      exact ⟨{(0,a)},by simp,by simp,by simp⟩
    rw [Multiset.sum_cons,← Multiset.singleton_add]
    exact hb.chain (ih (fun b h => hp b (by simp [h])))

theorem splitZeros (X : Bag) :
    ∃ Y : Bag, ∃ z : ℕ, X = Y + pad z ∧ ∀ x ∈ Y, 0 < x := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [pad_zero],by simp⟩
  | cons a X ih =>
    obtain ⟨Y,z,rfl,h⟩ := ih
    by_cases ha : a=0
    · refine ⟨Y,z+1,?_,h⟩
      rw [ha,← pad_add,← add_assoc,show pad 1 = ({0} : Bag) by simp [pad_eq],
          add_comm _ ({0} : Bag),Multiset.singleton_add]
    · refine ⟨a ::ₘ Y,z,by simp,?_⟩
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · omega
      exact h _ hx

theorem unitMatching (h : W.card=m) (hs : W.sum=m) :
    Both (stretch 0 m) W (stretch 1 m) := by
  obtain ⟨Y,z,rfl,hp⟩ := splitZeros W
  have he : Y.sum=m := by simpa [pad_eq] using hs
  obtain ⟨w,hw⟩ := unitPath Y hp
  rw [he] at hw
  have hc := hw.card
  simp only [Multiset.card_add,stretch,pad,seq_size] at hc h
  rwa [show z=w by omega]

def Transform (n m t : ℕ) (X : Bag) : Prop :=
  ∃ W : Bag, Carry n 0 X W ∧ Both (stretch 0 m) W (stretch t m)

theorem Transform.start (m : ℕ) : Transform 0 m 0 0 := by
  refine ⟨pad m,?_,fill 0 m⟩
  refine ⟨Multiset.replicate m (0 : Bag),by simp,?_,?_⟩
  · simp [pad_eq]
  · intro b hb
    obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hb
    simp

theorem Transform.one (h : Both (stretch 0 m) W (stretch t m)) :
    Transform 1 m t W := ⟨W, Carry.pure W,h⟩

theorem Transform.finish (h : Transform n m t X) (hm : 0<m) (j : ℕ) :
    Grouped (n+2) m (2*j+2*m-1+t) (X + stretch j (2*m)) := by
  obtain ⟨W,hW,hπ⟩ := h
  simpa only [Nat.zero_add] using Carry.finish (j:=j) hm hW hπ

theorem Transform.add (hx : Transform n m t X) (hy : Transform k m u Y) :
    Transform (n+k) m (t+u) (X+Y) := by
  obtain ⟨A,⟨s,rfl,hA,hs⟩,⟨p,hp,hp',hp''⟩⟩ := hx
  obtain ⟨B,⟨v,rfl,hB,hv⟩,⟨q,hq,hq',hq''⟩⟩ := hy
  obtain ⟨l,hl,hl',hl''⟩ := align (s:=s) (t:=p) Multiset.sum Prod.snd
    (by simpa using hA.trans hp'.symm)
  obtain ⟨r,hr,hr',hr''⟩ := align (s:=v) (t:=q) Multiset.sum Prod.snd
    (by simpa using hB.trans hq'.symm)
  let f := fun a : Bag × ℕ × ℕ => a.2.1+a.2.2
  let g := fun a : Bag × ℕ × ℕ => t+a.2.1
  have ej : l.map f = r.map g := by
    change l.map ((fun p : ℕ × ℕ => p.1+p.2) ∘ Prod.snd) =
      r.map ((t+·) ∘ Prod.fst ∘ Prod.snd)
    rw [← Multiset.map_map,← Multiset.map_map,← Multiset.map_map,hl',hr',hp'',hq,
      shift_stretch,Nat.add_zero]
  obtain ⟨w,hw,hw',hw''⟩ := align f g ej
  let row := fun a : (Bag × ℕ × ℕ) × (Bag × ℕ × ℕ) => a.1.1+a.2.1
  let step := fun a : (Bag × ℕ × ℕ) × (Bag × ℕ × ℕ) => (a.1.2.1,(row a).sum)
  have lh (a) (ha : a ∈ w) : a.1 ∈ l := by
    rw [← hw]
    exact Multiset.mem_map.mpr ⟨a,ha,rfl⟩
  have rh (a) (ha : a ∈ w) : a.2 ∈ r := by
    rw [← hw']
    exact Multiset.mem_map.mpr ⟨a,ha,rfl⟩
  refine ⟨(w.map row).map Multiset.sum,⟨w.map row,?_,by simp,?_⟩,w.map step,?_,?_,?_⟩
  · unfold row
    rw [Multiset.sum_map_add]
    change (w.map (Prod.fst ∘ Prod.fst)).sum+(w.map (Prod.fst ∘ Prod.snd)).sum = _
    rw [← Multiset.map_map,← Multiset.map_map,hw,hw',hl,hr]
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    have h₁ := hs _ (by rw [← hl];exact Multiset.mem_map.mpr ⟨a.1,lh a ha,rfl⟩ :
        a.1.1 ∈ s)
    have h₂ := hv _ (by rw [← hr];exact Multiset.mem_map.mpr ⟨a.2,rh a ha,rfl⟩ :
        a.2.1 ∈ v)
    simp [row,h₁,h₂]
  · rw [Multiset.map_map]
    change w.map (Prod.fst ∘ Prod.snd ∘ Prod.fst) = _
    rw [← Multiset.map_map,← Multiset.map_map,hw,hl',hp]
  · rw [Multiset.map_map,Multiset.map_map]
    rfl
  · have he : (w.map step).map (fun p => p.1+p.2) =
        w.map ((t+·) ∘ (fun p : ℕ × ℕ => p.1+p.2) ∘ Prod.snd ∘ Prod.snd) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro a ha
      have he := hw'' a ha
      have he₁ := hl'' a.1 (lh a ha)
      have he₂ := hr'' a.2 (rh a ha)
      simp only [Function.comp_apply,step,row,Multiset.sum_add,f,g] at he ⊢
      omega
    rw [he,← Multiset.map_map,← Multiset.map_map,← Multiset.map_map,hw',hr',hq'',
      shift_stretch]

end DenewadePair

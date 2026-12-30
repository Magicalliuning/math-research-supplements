import TurnDomain
import FiniteMotion

/-! The graph of a turn is covered by the finite volume-preserving
charts. The second coordinate records which turn is to come next. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter.Fan

def tag (F : Fan) (x y : Plane) (u : ℝ) := ∃ a, F.Face x a ∧ F.gap a y = u

def Edge (F : Fan) (p q : State) :=
  F.Turn p.1 p.2 q.1 ∧ F.tag q.1 (-p.1-q.1) q.2

variable {F : Fan} {p q r : State}

lemma Edge.next (h : F.Edge p q) : F.Turn q.1 q.2 (-p.1-q.1) := by
  refine ⟨?_,?_,h.2⟩
  · rw [cross_cycle (x := p.1) (by abel)]
    exact h.1.pos
  · rw [show -q.1-(-p.1-q.1) = p.1 by abel]
    linarith [h.1.perimeter]

lemma Edge.target (h : F.Edge p q) : q ∈ F.domain := by
  have ht := h.next
  refine ⟨F.point_mem (x := q.1) (y := -p.1-q.1) (z := -q.1-(-p.1-q.1))
    (by abel) ht.perimeter.le,?_⟩
  obtain ⟨a,ha,hu⟩ := ht.label
  have he := ha.total (y := -p.1-q.1) (z := -q.1-(-p.1-q.1)) (by abel)
  rw [hu,ht.perimeter] at he
  exact ⟨(F.gap_nn ha.1 _).trans_eq hu,
    (le_add_of_nonneg_right (F.gap_nn ha.1 _)).trans_eq he⟩

lemma Edge.close (h : F.Edge p q) (h' : F.Edge q r) (hq : q ∈ F.good) :
    -p.1-q.1 = r.1 := turn_unique (F.regular hq) h.next h'.1

lemma incoming (hp : p ∈ F.good) (hr : r ∈ F.good)
    (h : F.Edge p r) (h' : F.Edge q r) : p = q := by
  have he := turn_unique (F.regular hr) h.next h'.next
  have he' : p.1 = q.1 := neg_injective (sub_left_inj.mp he)
  obtain ⟨a,ha,hta⟩ := h.1.label
  obtain ⟨b,hb,htb⟩ := h'.1.label
  rw [← he'] at hb
  rw [(F.regular hp).single _ _ ha hb] at hta
  exact Prod.ext he' (hta.symm.trans htb)

lemma tag_meas {X : Type} [MeasurableSpace X] {x y : X → Plane} {u : X → ℝ}
    (F : Fan) (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) :
    MeasurableSet {s | F.tag (x s) (y s) (u s)} := by
  have he : {s | F.tag (x s) (y s) (u s)} =
      ⋃ a ∈ F.forms, {s | F.p (x s) = a (x s)} ∩ {s | F.gap a (y s) = u s} := by
    ext s
    simp only [tag,Face,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    simp only [and_assoc]
    exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,h⟩,fun ⟨a,ha,h⟩ => ⟨a,ha,h⟩⟩
  rw [he]
  exact F.forms.measurableSet_biUnion fun a _ =>
    (measurableSet_eq_fun (F.p_cont.measurable.comp hx) (a.continuous.measurable.comp hx)).inter
      (measurableSet_eq_fun ((F.gap_cont a).measurable.comp hy) hu)

lemma edge_meas (F : Fan) {T : State → State} (ht : Measurable T) :
    MeasurableSet {p | F.Edge p (T p)} := by
  let z (p : State) := -p.1-(T p).1
  have hz : Measurable z := measurable_fst.neg.sub ht.fst
  have he : {p | F.Edge p (T p)} =
      ({p | 0 < cross p.1 (T p).1} ∩
       {p | F.p p.1 + F.p (T p).1 + F.p (z p) = 2} ∩
       {p | F.tag p.1 (T p).1 p.2}) ∩
       {p | F.tag (T p).1 (z p) (T p).2} := by
    ext p
    exact ⟨fun h => ⟨⟨⟨h.1.pos,h.1.perimeter⟩,h.1.label⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.1,h.1.1.2,h.1.2⟩,h.2⟩⟩
  rw [he]
  have hm := F.p_cont.measurable
  exact (((measurableSet_lt measurable_const
    (cross_cont.measurable.comp (measurable_fst.prodMk ht.fst))).inter
      (measurableSet_eq_fun (((hm.comp measurable_fst).add (hm.comp ht.fst)).add
        (hm.comp hz)) measurable_const)).inter
    (F.tag_meas measurable_fst ht.fst measurable_snd)).inter (F.tag_meas ht.fst hz ht.snd)

def patch (i : Form × Form × Form) : Patch := (turn_patch i.1 i.2.1 i.2.2).choose

lemma patch_cover (hK : IsCompact F.region) (hp : p ∈ F.good) :
    ∃ i ∈ F.forms ×ˢ F.forms ×ˢ F.forms, F.Edge p ((patch i).val p) := by
  have hr := F.regular hp
  obtain ⟨y,ht⟩ := turn_exists hK hr
  obtain ⟨a,ha⟩ := F.support p.1
  obtain ⟨b,hb⟩ := F.support y
  obtain ⟨c,hc⟩ := F.support (-p.1-y)
  refine ⟨(a,b,c),Finset.mem_product.mpr ⟨ha.1,Finset.mem_product.mpr ⟨hb.1,hc.1⟩⟩,?_⟩
  have he : (patch (a,b,c)).val p = (y,F.gap b (-p.1-y)) :=
    (turn_patch a b c).choose_spec hr ht ha hb hc
  rw [he]
  exact ⟨ht,b,hb,rfl⟩

theorem motion (F : Fan) (hK : IsCompact F.region) :
    ∃ T : State → State, MeasurePreserving T (volume.restrict F.domain)
      (volume.restrict F.domain) ∧ ∀ᵐ p ∂volume.restrict F.domain, F.Edge p (T p) := by
  refine finite_motion (F.forms ×ˢ F.forms ×ˢ F.forms) (fun i => (patch i).val)
    (fun i => (patch i).property) F.domain_meas (F.domain_compact hK).measure_lt_top.ne
    F.good_meas F.good_sub F.good_ae F.Edge (fun i => F.edge_meas (patch i).val.measurable)
    (fun _ hp => patch_cover hK hp) (fun _ _ _ h => h.target) ?_
  exact fun _ hp _ _ _ hr h h' => incoming hp hr h h'

end Wang.Perimeter.Fan

import Network
/-!
Decoding a whole sequence of local substitutions, with a constructive
choice of binary refinements in the other direction.
Liuning Peng with OpenAI Codex.
-/
namespace BlockNetwork
abbrev Log := List (Packet × Packet)

def restore : Log → Forest → Forest
  | [], R => R
  | (B,D) :: rest, R =>
      let prev := restore rest R
      undo B D (prev.erase D)

def removed (L : Log) : Packet := (L.map (fun p => p.1.sum) : Multiset Label)

def ordered (L : Log) := ∀ p ∈ L, (∀ w ∈ p.1, w.1 < p.1.sum.1) ∧ p.1.sum.1 < p.2.sum.1

theorem reversible {A X : Packet} (V : Packet) (P : Forest)
    (ass : P.map Multiset.sum = A+V) (s : P.sum = X+V) (g : ∀ B ∈ P, proper B) :
    ∃ (Q : Forest) (L : Log), Q.map Multiset.sum = A ∧ Q.sum = X ∧ (∀ B ∈ Q, proper B) ∧
      restore L Q = P ∧ removed L = V ∧ ordered L := by
  induction V using Multiset.induction_on generalizing P with
  | empty =>
    exact ⟨P,[],by simpa using ass,by simpa using s,g,rfl,rfl,by simp [ordered]⟩
  | cons v V ih =>
    rw [← Multiset.singleton_add,← add_assoc,add_comm A ({v} : Packet),add_assoc] at ass
    rw [← Multiset.singleton_add,← add_assoc,add_comm X ({v} : Packet),add_assoc] at s
    obtain ⟨B,D,R,b,source,child,parent,ea,ex,proper⟩ := splice ass s g
    obtain ⟨Q,L,ha,hx,hp,e,r,o⟩ := ih _ ea ex proper
    refine ⟨Q,(B,D)::L,ha,hx,hp,?_,?_,?_⟩
    · simp [restore,e,source]
    · change B.sum ::ₘ removed L = v ::ₘ V
      rw [b,r]
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z; simpa only [b] using And.intro child parent
      · exact o z h

lemma Network.union {A X B Y : Packet} (l : Network A X) (r : Network B Y) :
    Network (A+B) (X+Y) := by
  obtain ⟨V,P,pa,px,pg⟩ := l
  obtain ⟨W,Q,qb,qy,qg⟩ := r
  refine ⟨V+W,P+Q,?_,?_,?_⟩
  · rw [Multiset.map_add,pa,qb]; ac_rfl
  · rw [Multiset.sum_add,px,qy]; ac_rfl
  · intro Z h; exact (Multiset.mem_add.mp h).elim (pg Z) (qg Z)

lemma refine_one (B : Packet) (p : proper B) : Network {B.sum} B := by
  induction B using Multiset.induction_on with
  | empty => have := p.1; simp at this
  | cons i R ih =>
    have pi := p.2 i (by simp)
    have pr : positive R := fun v hv => p.2 v (by simp [hv])
    by_cases two : (i ::ₘ R).card = 2
    · exact ⟨0,{i ::ₘ R},by simp,by simp,by simpa [binary,two] using p.2⟩
    have le : 2 ≤ R.card := by
      have := p.1; rw [Multiset.card_cons] at two this; omega
    obtain ⟨V,P,a,x,g⟩ := ih ⟨le,pr⟩
    let D : Packet := {i,R.sum}
    have ds : D.sum = (i ::ₘ R).sum := by simp [D]
    have dg : binary D := by
      have h := rank R pr
      simp [binary,D,positive]; omega
    refine ⟨{R.sum}+V, D ::ₘ P,?_,?_,?_⟩
    · rw [Multiset.map_cons,ds,a,Multiset.singleton_add,Multiset.singleton_add]
    · rw [Multiset.sum_cons,x,← Multiset.singleton_add]
      have ed : D = {i}+({R.sum} : Packet) := by simp [D,Multiset.singleton_add]
      rw [ed,add_add_add_comm]
    · intro W hw
      rcases Multiset.mem_cons.mp hw with rfl|hm
      · exact dg
      · exact g W hm

theorem network_iff {A X : Packet} : Network A X ↔ realizes proper A X := by
  constructor
  · rintro ⟨V,P,a,x,g⟩
    exact cancel V ⟨P,a,x,fun B hb => ⟨(g B hb).1.ge,(g B hb).2⟩⟩
  · rintro ⟨P,rfl,rfl,g⟩
    induction P using Multiset.induction_on with
    | empty => exact ⟨0,0,by simp,by simp,by simp⟩
    | cons B P ih =>
      rw [Multiset.map_cons,← Multiset.singleton_add,Multiset.sum_cons]
      exact (refine_one B (g B (by simp))).union (ih (fun X h => g X (by simp [h])))

end BlockNetwork

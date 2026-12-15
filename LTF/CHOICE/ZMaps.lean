import LTF.CHOICE.ZMeaning

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

variable {p : T → Z} {A : X → Prop}

theorem allNames
    (a : ∀ v, Name w (w.put e (Source.closedCode k) v) (inc k) k v →
      Real w (w.put e (Source.closedCode k) v) (inc k) (p k) (A v)) :
    Real w e k (allZ p) (∀ v, A v) :=
  every (fun v => a v (fresh ..))

theorem pick
    (a : ∀ v, Name w (w.put e (Source.closedCode k) v) (inc k) k v →
      Real w (w.put e (Source.closedCode k) v) (inc k) (p k) (A v)) :
    Real w e k (exZ p) (∃ v, A v) :=
  witness (fun v => a v (fresh ..))

theorem allMembers (b : Name w e k i x)
    (a : ∀ v, Name w (w.put e (Source.closedCode k) v) (inc k) k v →
      Real w (w.put e (Source.closedCode k) v) (inc k) (p k) (A v)) :
    Real w e k (onSet i p) (∀ v, w.mem v x → A v) :=
  eachIn b (fun v => a v (fresh ..))

theorem pickMember (b : Name w e k i x)
    (a : ∀ v, Name w (w.put e (Source.closedCode k) v) (inc k) k v →
      Real w (w.put e (Source.closedCode k) v) (inc k) (p k) (A v)) :
    Real w e k (inSet i p) (∃ v, w.mem v x ∧ A v) :=
  someIn b (fun v => a v (fresh ..))

theorem graph (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (functionOn i j) (H6.FiniteGraph.FunctionOn w.mem x y) := by
  refine (functionOnAt a b).convert (and_congr ?_ Iff.rfl)
  constructor
  · intro H p hp
    obtain ⟨d,hd,c,f⟩ := H p hp
    exact ⟨d,c,hd,f⟩
  · intro H p hp
    obtain ⟨d,c,hd,f⟩ := H p hp
    exact ⟨d,hd,c,f⟩

theorem mapsAt (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (maps i j l) (H6.FiniteGraph.Maps w.mem x y z) := by
  unfold maps H6.FiniteGraph.Maps all₂
  apply Real.both (graph a b)
  apply allNames
  intro d D
  apply allNames
  intro f F
  exact (atEntry ((a.up d).up f) (D.up f) F).imp (edgeAt F ((c.up d).up f))

theorem mapping (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (maps i j l) (G.MapsTo w.mem x y z) :=
  (mapsAt a b c).convert (TOP2.mapsTo_iff ..).symm

theorem subsetAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (subSet i j) (G.Sub w.mem x y) := by
  unfold subSet G.Sub
  apply allMembers a
  exact fun d D => edgeAt D (b.up d)

theorem transAt (a : Name w e k i x) : Real w e k (transZ i) (G.Closed w.mem x) := by
  unfold transZ G.Closed
  apply allMembers a
  exact fun d D => subsetAt D (a.up d)

theorem omegaAt (a : Name w e k i x) :
    Real w e k (omegaZ i) (∀ d, w.mem d x ↔ Arithmetic.Natural w.mem d) := by
  unfold omegaZ
  apply allNames
  exact fun d D => (edgeAt D (a.up d)).iff' (natural D)

#print axioms mapping
end LTF.CHOICE.Scheme

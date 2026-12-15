import LTF.RULES.RankTailCodedChoice
import LTF.RULES.RankTailWindowRecode
import LTF.RULES.RankTailConditionalFinite

/-! Preservation of the actual lower window rules under a critical
patch. At its own degree only the chosen class's instance and self
targets remain; distribution is discharged by conditional leastness. -/
namespace LTF.RULES.RankTail.WindowLaws
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p plan top r q c e root rootEnv chosen : M}

private theorem instanceHull {x y a d : M}
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (rank : Degree (atom 4 x a) q) (lower : lt q r) :
    RankBoolean.Hull r (KeyTruth.instCode x a d) := by
  obtain ⟨t,targetRank⟩ := KeyDegree.total d
  exact RankBoolean.imply
    (RankBoolean.base ⟨RawTree.wfAllIntro x wf,q,rank,lower⟩)
    (RankBoolean.base ⟨RawTree.substWF wf sub,t,targetRank,
      lt_trans (KeyDegree.substitutedBelow wf safe sub rank targetRank) lower⟩)

private theorem distributionHull {i a b : M}
    (wa : WF a) (wb : WF b)
    (rank : Degree (atom 4 i (atom 3 a b)) q) (lower : lt q r) :
    RankBoolean.Hull r (DistGeneral.code i a b) :=
  RankBoolean.imply
    (RankBoolean.base ⟨RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb),q,rank,lower⟩)
    (DistRank.consequentBelow wa wb rank (.inl lower))

private theorem bodyHull {i a : M}
    (wf : WF a) (rank : Degree (atom 4 i a) q) (inside : le q r) :
    RankBoolean.Hull r a := by
  obtain ⟨t,bodyRank⟩ := KeyDegree.total a
  exact RankBoolean.base ⟨wf,t,bodyRank,
    lt_of_lt_of_le (KeyDegree.forallBody wf rank bodyRank) inside⟩

private theorem atBelow
    (agreement : ∀ c e, RankBoolean.Hull r c →
      (Truncate.Read Q c e ↔ Truncate.Read P c e))
    (lower : lt q r) (old : MajorWindow.ValidAt P h q c e) :
    MajorWindow.ValidAt Q h q c e := by
  intro admitted
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub rank
    subst c
    exact (agreement _ e (instanceHull wf safe sub rank lower)).mpr
      ((old admitted).1 x y a d rfl wf safe sub rank)
  · intro i a b shape wa wb absent rank
    subst c
    exact (agreement _ e (distributionHull wa wb rank lower)).mpr
      ((old admitted).2.1 i a b rfl wa wb absent rank)
  · intro i a shape wf rank yes
    subst c
    have head : RankBoolean.Hull r (atom 4 i a) :=
      RankBoolean.base ⟨RawTree.wfAllIntro i wf,q,rank,lower⟩
    exact (agreement a e (bodyHull wf rank (.inl lower))).mpr
      ((old admitted).2.2 i a rfl wf rank ((agreement _ e head).mp yes))

theorem below (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen) (lower : lt q r) :
    MajorWindow.Valid (WindowPatch.Terminal P h p plan top r chosen) h plan q ↔
      MajorWindow.Valid P h plan q := by
  have agreement (c e : M) (member : RankBoolean.Hull r c) :
      Truncate.Read (WindowPatch.Terminal P h p plan top r chosen) c e ↔
        Truncate.Read P c e :=
    WindowPatch.lowerRead predicate formed degree origin member
  constructor
  · intro valid c e window lookup small
    exact atBelow (fun c e member => (agreement c e member).symm) lower
      (valid c e window lookup small)
  · intro valid c e window lookup small
    exact atBelow agreement lower (valid c e window lookup small)

/-- Every nonchosen current-degree rule survives. The only remaining
instance/self inputs concern real aliases of the chosen key inside
this exact degree's lookup window. -/
theorem sameFinite (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (instances : ∀ x y a d e window, Lookup plan r window →
      lt (pair (KeyTruth.instCode x a d) e) window →
      Assignment.Admissible (names h) e →
      WF a → Safe x y a → Subst x y a d →
      Key.Graph (num 0) e (atom 4 x a) chosen → Truncate.Read P d e)
    (self : ∀ i a e window, Lookup plan r window →
      lt (pair (atom 4 i a) e) window →
      Assignment.Admissible (names h) e → WF a →
      Key.Graph (num 0) e (atom 4 i a) chosen → Truncate.Read P a e)
    (distributions : ∀ i a b e window, Lookup plan r window →
      lt (pair (DistGeneral.code i a b) e) window →
      Assignment.Admissible (names h) e → WF a → WF b → Absent i a →
      Key.Graph (num 0) e (atom 4 i (atom 3 a b)) chosen →
      Truncate.Read (WindowPatch.Terminal P h p plan top r chosen)
        (DistGeneral.code i a b) e)
    (old : MajorWindow.Valid P h plan r) :
    MajorWindow.Valid (WindowPatch.Terminal P h p plan top r chosen) h plan r := by
  let New := WindowPatch.Terminal P h p plan top r chosen
  have newPredicate : Definable New :=
    WindowPatch.terminalDefined predicate h p plan top r chosen
  have agreement (c e : M) (member : RankBoolean.Hull r c) :
      Truncate.Read New c e ↔ Truncate.Read P c e :=
    WindowPatch.lowerRead predicate formed degree origin member
  intro c e window lookup small admitted
  have before := old c e window lookup small admitted
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub rank
    subst c
    apply (Truncate.implication newPredicate (atom 4 x a) d e).mpr
    intro head
    obtain ⟨key,graph⟩ := Key.total e (atom 4 x a) (num 0)
    obtain ⟨t,targetRank⟩ := KeyDegree.total d
    have target : RankBoolean.Hull r d :=
      RankBoolean.base ⟨RawTree.substWF wf sub,t,targetRank,
        KeyDegree.substitutedBelow wf safe sub rank targetRank⟩
    apply (agreement d e target).mpr
    rcases (WindowPatch.head predicate wf graph rank).mp head with ⟨previous,_⟩ | equal
    · exact (Truncate.implication predicate (atom 4 x a) d e).mp
        (before.1 x y a d rfl wf safe sub rank) previous
    · exact instances x y a d e window lookup small admitted wf safe sub (equal ▸ graph)
  · intro i a b shape wa wb absent rank
    subst c
    apply (Truncate.implication newPredicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
    intro head
    obtain ⟨key,graph⟩ := Key.total e (atom 4 i (atom 3 a b)) (num 0)
    rcases (WindowPatch.head predicate (RawTree.wfImpIntro wa wb) graph rank).mp head with
      ⟨previous,_⟩ | equal
    · exact (agreement _ e (DistRank.consequent wa wb rank)).mpr
        ((Truncate.implication predicate
          (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mp
          (before.2.1 i a b rfl wa wb absent rank) previous)
    · exact (Truncate.implication newPredicate
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mp
        (distributions i a b e window lookup small admitted wa wb absent (equal ▸ graph)) head
  · intro i a shape wf rank head
    subst c
    obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
    apply (agreement a e (bodyHull wf rank (le_refl r))).mpr
    rcases (WindowPatch.head predicate wf graph rank).mp head with ⟨previous,_⟩ | equal
    · exact before.2.2 i a rfl wf rank previous
    · exact self i a e window lookup small admitted wf (equal ▸ graph)


theorem same (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (instances : ∀ x y a d e window, Lookup plan r window →
      lt (pair (KeyTruth.instCode x a d) e) window →
      Assignment.Admissible (names h) e →
      WF a → Safe x y a → Subst x y a d →
      Key.Graph (num 0) e (atom 4 x a) chosen → Truncate.Read P d e)
    (self : ∀ i a e window, Lookup plan r window →
      lt (pair (atom 4 i a) e) window →
      Assignment.Admissible (names h) e → WF a →
      Key.Graph (num 0) e (atom 4 i a) chosen → Truncate.Read P a e)
    (distributions : ∀ i a b e, WF a → WF b → Absent i a →
      Key.Graph (num 0) e (atom 4 i (atom 3 a b)) chosen →
      Truncate.Read (WindowPatch.Terminal P h p plan top r chosen)
        (DistGeneral.code i a b) e)
    (old : MajorWindow.Valid P h plan r) :
    MajorWindow.Valid (WindowPatch.Terminal P h p plan top r chosen) h plan r := by
  exact sameFinite predicate formed degree origin instances self
    (fun i a b e _ _ _ _ wa wb absent graph =>
      distributions i a b e wa wb absent graph) old

#print axioms below
#print axioms sameFinite
#print axioms same
end LTF.RULES.RankTail.WindowLaws

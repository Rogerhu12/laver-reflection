import LTF.CHOICE.ZLanguage

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

theorem atomAt (d : Nat) {p : T → T → Z} {P : X → X → Prop}
    (rel : ∀ {e' k' i' j' x' y'}, Name w e' k' i' x' → Name w e' k' j' y' →
      Real w e' k' (p i' j') (P x' y'))
    (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (atomClause i j l d p) (H6.Atomic.Rule w.mem d P x y z) := by
  unfold atomClause H6.Atomic.Rule all₃ all₂ ex₂
  apply allNames
  intro f F
  apply allNames
  intro g G'
  apply allNames
  intro u U
  have N := ((a.up f).up g).up u
  have L := ((b.up f).up g).up u
  have S' := ((c.up f).up g).up u
  have I := (F.up g).up u
  have J := G'.up u
  apply Real.imp ((edgeAt I N).both ((edgeAt J N).both (binaryAt d U I J)))
  apply Real.iff' (atEntry L U S')
  apply pick
  intro r R
  apply pick
  intro t T'
  have A := (S'.up r).up t
  exact (atEntry A ((I.up r).up t) (R.up t)).both
    ((atEntry A ((J.up r).up t) T').both (rel (R.up t) T'))

theorem exceptAt (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (agreeExcept i j l) (TOP2.AgreesOff w.mem x y z) := by
  unfold agreeExcept TOP2.AgreesOff all₂
  apply allNames
  intro d D
  apply allNames
  intro f F
  have A := (a.up d).up f
  have U := D.up f
  have ne := (equalAt A U).neg.convert (Q := d ≠ x)
    ⟨fun h h' => h h'.symm,fun h h' => h h'.symm⟩
  exact (ne.both (atEntry ((b.up d).up f) U F)).imp
    (atEntry ((c.up d).up f) U F)

theorem domainAt (a : Name w e k i x) (b : Name w e k j y)
    (c : Name w e k l z) (d : Name w e k h u) :
    Real w e k (onSet h fun q => inSet l fun p => exZ fun g =>
      joinZ andS (maps g i j) (ordered q p g))
      (TOP2.TableDomain w.mem x y z u) := by
  unfold TOP2.TableDomain
  apply allMembers d
  intro q Q
  refine Real.convert (P := ∃ p, w.mem p z ∧ ∃ g,
    H6.FiniteGraph.Maps w.mem g x y ∧ G.OP w.mem p g q) ?_ ?_
  · apply pickMember (c.up q)
    intro f F
    apply pick
    intro g G'
    exact (mapsAt G' (((a.up q).up f).up g) (((b.up q).up f).up g)).both
      (op (F.up g) G' ((Q.up f).up g))
  constructor
  · rintro ⟨p,hp,g,mg,o⟩
    exact ⟨p,g,hp,mg,o⟩
  · rintro ⟨p,g,hp,mg,o⟩
    exact ⟨p,hp,g,mg,o⟩

#print axioms atomAt
end LTF.CHOICE.Scheme

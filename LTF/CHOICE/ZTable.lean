import LTF.CHOICE.ZAtoms

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

theorem satAt (a : Name w e k i x) (b : Name w e k j y)
    (c : Name w e k l z) (d : Name w e k h u) :
    Real w e k (satisfaction i j l h) (TOP2.FullTable w.mem x y z u) := by
  unfold satisfaction TOP2.FullTable
  apply Real.both (domainAt a b c d)
  apply allNames
  intro f F
  have N := a.up f
  have V := b.up f
  have L := c.up f
  have R := d.up f
  apply Real.imp (mapsAt F N V)
  unfold TOP2.RulesAt
  apply Real.both (atomAt 0 (p := eqZ) (P := Eq) (fun i j => equalAt i j) N R F)
  apply Real.both (atomAt 1 (p := memZ) (P := w.mem) (fun i j => edgeAt i j) N R F)
  apply Real.both
  · unfold all₂
    apply allNames
    intro g G'
    apply allNames
    intro p P
    have A := G'.up p
    have S' := (F.up g).up p
    have U := (R.up g).up p
    exact ((edgeAt A ((L.up g).up p)).both (unaryAt 2 P A)).imp
      ((atEntry U P S').iff' (atEntry U A S').neg)
  apply Real.both
  · unfold all₃ all₂
    apply allNames
    intro g G'
    apply allNames
    intro q Q
    apply allNames
    intro p P
    have A := (G'.up q).up p
    have B' := Q.up p
    have S' := ((F.up g).up q).up p
    have U := ((R.up g).up q).up p
    have W := ((L.up g).up q).up p
    exact ((edgeAt A W).both ((edgeAt B' W).both (binaryAt 3 P A B'))).imp
      ((atEntry U P S').iff' ((atEntry U A S').imp (atEntry U B' S')))
  unfold all₃ all₂
  apply allNames
  intro g G'
  apply allNames
  intro q Q
  apply allNames
  intro p P
  have I := (G'.up q).up p
  have A := Q.up p
  have S' := ((F.up g).up q).up p
  have U := ((R.up g).up q).up p
  have W := ((L.up g).up q).up p
  have J := ((N.up g).up q).up p
  have K := ((V.up g).up q).up p
  apply Real.imp ((edgeAt I J).both ((edgeAt A W).both (binaryAt 4 P I A)))
  apply Real.iff' (atEntry U P S')
  unfold TOP2.AllValue
  apply allNames
  intro r T'
  exact ((mapsAt T' (J.up r) (K.up r)).both (exceptAt (I.up r) (S'.up r) T')).imp
    (atEntry (U.up r) (A.up r) T')

#print axioms satAt
end LTF.CHOICE.Scheme

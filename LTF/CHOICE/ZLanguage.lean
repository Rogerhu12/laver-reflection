import LTF.CHOICE.ZMaps

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

theorem finiteAt (d : Nat) (a : Name w e k i x) :
    Real w e k (finiteZ d i) (B.IsNum w.mem d x) := by
  induction d generalizing e i k x with
  | zero => exact empty a
  | succ d ih =>
    rw [finiteZ,B.IsNum]
    apply pick
    intro z Z'
    exact (ih Z').both (nextAt Z' (a.up z))

theorem unaryAt (d : Nat) (p : Name w e k i x) (a : Name w e k j y) :
    Real w e k (unaryZ d i j) (H6.Atomic.Tagged w.mem d x y) := by
  unfold unaryZ H6.Atomic.Tagged
  apply pick
  intro z Z'
  exact (finiteAt d Z').both (op Z' (a.up z) (p.up z))

theorem binaryAt (d : Nat) (p : Name w e k i x) (a : Name w e k j y)
    (b : Name w e k l z) :
    Real w e k (binaryZ d i j l) (H6.Atomic.Node w.mem d x y z) := by
  unfold binaryZ H6.Atomic.Node
  apply pick
  intro c C
  exact (op (a.up c) (b.up c) C).both (unaryAt d (p.up c) C)

theorem closedAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (closedUnder i j) (TOP2.Generated w.mem x y) := by
  unfold closedUnder TOP2.Generated H6.Atomic.Generated all₃ all₂
  apply Real.both
  · apply allNames
    intro f F
    apply allNames
    intro g G'
    apply allNames
    intro p P
    have N := ((a.up f).up g).up p
    have U := (F.up g).up p
    have V := G'.up p
    exact ((edgeAt U N).both ((edgeAt V N).both
      ((binaryAt 0 P U V).alt (binaryAt 1 P U V)))).imp
      (edgeAt P (((b.up f).up g).up p))
  apply Real.both
  · apply allNames
    intro f F
    apply allNames
    intro p P
    have L := (b.up f).up p
    exact ((edgeAt (F.up p) L).both (unaryAt 2 P (F.up p))).imp (edgeAt P L)
  apply Real.both
  · apply allNames
    intro f F
    apply allNames
    intro g G'
    apply allNames
    intro p P
    have L := ((b.up f).up g).up p
    have U := (F.up g).up p
    have V := G'.up p
    exact ((edgeAt U L).both ((edgeAt V L).both (binaryAt 3 P U V))).imp (edgeAt P L)
  apply allNames
  intro f F
  apply allNames
  intro g G'
  apply allNames
  intro p P
  have N := ((a.up f).up g).up p
  have L := ((b.up f).up g).up p
  have U := (F.up g).up p
  have V := G'.up p
  exact ((edgeAt U N).both ((edgeAt V L).both (binaryAt 4 P U V))).imp (edgeAt P L)

theorem languageAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (language i j) (TOP2.Language w.mem x y) := by
  unfold language TOP2.Language
  apply Real.both (closedAt a b)
  apply allNames
  intro c C
  exact (closedAt (a.up c) C).imp (subsetAt (b.up c) C)

#print axioms languageAt
end LTF.CHOICE.Scheme

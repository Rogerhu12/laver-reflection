import LTF.CHOICE.ZStage
import LTF.CHOICE.ZElementary

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

def Critical (r : X → X → Prop) (f l m : X) :=
  ∃ D u, G.Next r m D ∧ G.MapsTo r u D l ∧
    (∃ o a, G.EmptyAt r o ∧ G.Reads r u o a ∧ G.Ordinal r a ∧
      ¬ G.Reads r f a a ∧ (∀ b, r b a → G.Reads r f b b)) ∧
    (∀ i, r i m → ∃ j x y, G.Next r i j ∧ G.Reads r u i x ∧
      G.Reads r u j y ∧ G.Reads r f x y)

theorem criticalAt (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (critical i j l) (Critical w.mem x y z) := by
  unfold critical Critical ex₃ ex₂
  apply pick
  intro d D
  apply pick
  intro f F
  have A := (a.up d).up f
  have C := (c.up d).up f
  apply Real.both (nextAt C (D.up f))
  apply Real.both (mapping F (D.up f) ((b.up d).up f))
  apply Real.both
  · apply pick
    intro o O
    apply pick
    intro p P
    have E := (A.up o).up p
    apply Real.both (empty (O.up p))
    apply Real.both (atEntry ((F.up o).up p) (O.up p) P)
    apply Real.both (ordinalAt P)
    apply Real.both (atEntry E P P).neg
    apply allMembers P
    exact fun q Q => atEntry (E.up q) Q Q
  apply allMembers C
  intro q Q
  apply pick
  intro g G'
  apply pick
  intro r R
  apply pick
  intro p P
  have I := ((Q.up g).up r).up p
  have J := (G'.up r).up p
  have U := (((F.up q).up g).up r).up p
  have E := (((A.up q).up g).up r).up p
  exact (nextAt I J).both ((atEntry U I (R.up p)).both
    ((atEntry U J P).both (atEntry E (R.up p) P)))

theorem Real.andThen {p q : Z} {P Q : Prop} (a : Real w e k p P)
    (b : P → Real w e k q Q) : Real w e k (joinZ andS p q) (P ∧ Q) := by
  refine (w.conjAt (Source.closedCode (p k)) (Source.closedCode (q k)) e).trans ?_
  constructor
  · rintro ⟨h,t⟩
    exact ⟨a.mp h,(b (a.mp h)).mp t⟩
  · rintro ⟨h,t⟩
    exact ⟨a.mpr h,(b h).mpr t⟩

#print axioms criticalAt
end LTF.CHOICE.Scheme

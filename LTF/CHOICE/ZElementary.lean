import LTF.CHOICE.ZTable

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

theorem transportAt (a : Name w e k i x) (b : Name w e k j y)
    (c : Name w e k l z) (d : Name w e k h u) :
    Real w e k (transport i j l h) (H6.Atomic.Transport w.mem x y z u) := by
  unfold transport H6.Atomic.Transport ex₂
  apply allMembers b
  intro f F
  apply pick
  intro g G'
  apply pick
  intro q Q
  have I := (F.up g).up q
  have A := G'.up q
  exact (atEntry (((c.up f).up g).up q) I A).both
    ((atEntry (((d.up f).up g).up q) I Q).both (atEntry (((a.up f).up g).up q) A Q))

theorem agreementAt {o : T}
    (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z)
    (d : Name w e k h u) (f : Name w e k m v) (g : Name w e k n s)
    (q : Name w e k o t) :
    Real w e k (allZ fun r => joinZ impS (maps r j l)
      (exZ fun p => joinZ andS (maps p j h) (joinZ andS (transport i j r p)
        (onSet m fun b' => joinZ iffS (atZ n b' r) (atZ o b' p)))))
      (G.Internal.Agreement w.mem x y z u v s t) := by
  refine Real.convert ?_ (TOP2.agreement_iff x y z u v s t).symm
  unfold H6.Atomic.Agree
  apply allNames
  intro r R
  apply Real.imp (mapsAt R (b.up r) (c.up r))
  apply pick
  intro p P
  have N := (b.up r).up p
  apply Real.both (mapsAt P N ((d.up r).up p))
  apply Real.both (transportAt ((a.up r).up p) N (R.up p) P)
  apply allMembers ((f.up r).up p)
  intro j' J
  exact (atEntry (((g.up r).up p).up j') J ((R.up p).up j')).iff'
    (atEntry (((q.up r).up p).up j') J (P.up j'))

theorem elementaryAt (a : Name w e k i x) (b : Name w e k j y)
    (c : Name w e k l z) (omega : ∀ d, w.mem d u ↔ Arithmetic.Natural w.mem d) :
    Real w e k (elementary i j l) (G.Internal.Elementary w.mem
      (TOP2.internalForms w.mem) u x y z) := by
  unfold elementary G.Internal.Elementary
  apply Real.both (mapping a b c)
  apply allNames
  intro d D
  apply Real.imp ((natural D).convert (omega d).symm)
  unfold ex₃ ex₂
  apply pick
  intro f F
  apply pick
  intro r R
  apply pick
  intro p P
  have N := ((D.up f).up r).up p
  have L := (F.up r).up p
  have V := (((b.up d).up f).up r).up p
  have W := (((c.up d).up f).up r).up p
  have E := (((a.up d).up f).up r).up p
  exact (languageAt N L).both ((satAt N V L (R.up p)).both
    ((satAt N W L P).both (agreementAt E N V W L (R.up p) P)))

#print axioms elementaryAt
end LTF.CHOICE.Scheme

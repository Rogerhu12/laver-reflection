import LTF.RULES.RankTailOwnResponses

/-! Uniform arithmetic definition of the genuine simultaneous
response factory, including its actual extendible continuations. -/
namespace LTF.RULES.RankTail.OwnResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old key : M}

theorem cofinalDefined (h r seedP seedS : M) :
    Definable₃ (Cofinal h r seedP seedS) := by
  unfold Definable₃ Cofinal Free.Includes ResponsePrefixes.NoNegativeBelow
    ExtendibleTables.Prefix atom le
  repeat' first
    | apply app₃ (ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.defined
        (AtomicResponses.familyDefined h r seedP seedS))
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem Cofinal.stable (responses : Cofinal h r seedP seedS k old key) :
    ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old := by
  intro requested _
  obtain ⟨cut,fresh,p,s,u,v,large,above,box,mask,keep,left,right,
    joint,atoms,matching,ready,safe,continued⟩ := responses requested
  exact ⟨fresh,
    ⟨⟨p,s,u,v,weakenBound mask large,keep,left,right,joint.restrict large⟩,
      atoms.restrict large⟩,matching⟩

#print axioms cofinalDefined
#print axioms Cofinal.stable
end LTF.RULES.RankTail.OwnResponses

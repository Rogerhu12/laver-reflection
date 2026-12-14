import LTF.RULES.RankTailPinnedMinimum

/-! Forget a literal seed enlargement only in the forward direction.
The final own-response witness uses the extendible requested cutoff,
with its actual Mask and table restricted to that very cutoff. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS originalP originalS k old l base rows goalCut columns
  q chosen keyCut limit graph positive negative : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

theorem Family.atomicOfIncludes {cut table : M}
    (included : Free.Includes originalP originalS seedP seedS)
    (source : FamilyHere cut table) :
    AtomicResponses.Family h r originalP originalS cut table := by
  obtain ⟨⟨p,s,u,v,mask,keep,left,right,joint⟩,atoms⟩ := source.atomic
  refine ⟨⟨p,s,u,v,mask,?_,left,right,joint⟩,atoms⟩
  exact ⟨fun c e hit => keep.1 c e (included.1 c e hit),
    fun c e hit => keep.2 c e (included.2 c e hit)⟩

theorem toAtomicOfIncludes {cut table : M}
    (included : Free.Includes originalP originalS seedP seedS)
    (source : ExtendibleTables.Extendible FamilyHere cut table) :
    ExtendibleTables.Extendible
      (AtomicResponses.Family h r originalP originalS) cut table :=
  source.map (fun _ _ member => Family.atomicOfIncludes included member)

/-- This is an actual OwnResponses.Cofinal witness for the original
seed. The pinned family may use a larger seed, but no prefix outside
the same real continuation is asserted to be extendible. -/
theorem Minimum.cofinal (selected : MinimumHere)
    (room : le k l) (within : le selected.degree r)
    (included : Free.Includes originalP originalS seedP seedS) :
    OwnResponses.Cofinal h r originalP originalS
      selected.historyCut selected.history selected.key := by
  intro requested
  let demand := add requested (pair requested requested)
  have lower : le requested demand := le_add_right requested (pair requested requested)
  obtain ⟨cut,table,after,above,good,history,continued,own,safe⟩ :=
    Minimum.answer selected room within demand
  obtain ⟨actual,p,s,u,v,large,_,_,_,_,mask,keep,left,right,joint,atoms,
    _,_,_,_,_,_⟩ := good
  have originalKeep : Free.Includes originalP originalS p s :=
    ⟨fun c e hit => keep.1 c e (included.1 c e hit),
      fun c e hit => keep.2 c e (included.2 c e hit)⟩
  have box : le (pair requested requested) cut :=
    le_trans (le_add_left requested (pair requested requested)) after
  have boundedSafety := safe actual p s u v large mask left right joint
  refine ⟨cut,table,p,s,u,v,le_trans lower after,above,box,
    weakenBound mask large,originalKeep,left,right,joint.restrict large,
    atoms.restrict large,history,OwnResponses.OwnReady.lower own lower,?_,
    toAtomicOfIncludes included continued⟩
  intro i body env small typed origin
  exact boundedSafety i body env (lt_of_lt_of_le small lower) typed origin

#print axioms Family.atomicOfIncludes
#print axioms toAtomicOfIncludes
#print axioms Minimum.cofinal
end LTF.RULES.RankTail.FiniteRefutation.Pinned

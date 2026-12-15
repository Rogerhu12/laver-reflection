import LTF.TOPJOIN.Track

/-! Definability of the finite observations precedes the use of the
branch principle. The upper bound is itself a variable in the PA
model, including in the orbit condition. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i j n a b c x y z q e f : M}

theorem mappedDef : Definable₂ (Mapped (M := M)) := by
  unfold Definable₂ Mapped shift
  repeat' first
    | apply LTF.H6.Assignment.dpLookup
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem mapsDef : Definable₂ (fun k u : M => MapsAt k (bit u)) := by
  unfold Definable₂ MapsAt E
  repeat' first
    | apply app₂ mappedDef
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem closedDef (z : M) : Definable₂ (fun k u : M => ClosedAt k (bit u) z) := by
  unfold Definable₂ ClosedAt R address
  repeat' first
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem tvDef (z : M) : Definable₂ (fun k u : M => TVAt k (bit u) z) := by
  unfold Definable₂ TVAt MemberAt R address witness address quant LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply app₄ changeDef
    | apply LTF.H6.Assignment.dpLookup
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem segmentDef (z : M) : Definable₂ (fun k u : M => SegmentAt k (bit u) z) := by
  refine dp_and ?_ (dp_and (closedDef z) (tvDef z))
  exact dp_imp (dp_lt (dt_const _) (dt_var 0)) (dp_bit (dt_var 1) (dt_const _))

theorem movesDef (D : M) : Definable₂ (fun k u : M => MovesAt D k (bit u)) := by
  unfold Definable₂ MovesAt MemberAt R address le
  repeat' first
    | apply app₂ trackDef
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem storeDef : Definable₂ (fun k u : M => StoreAt k (bit u)) := by
  unfold Definable₂ StoreAt forward PairObs TwoAt MemberAt R E slotA slotB slotC shift address
  repeat' first
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem readAtDef : Definable₂ (fun k u : M => ReadAt k (bit u)) := by
  unfold Definable₂ ReadAt backward PairObs TwoAt MemberAt R E shift slotA slotB slotC address
  repeat' first
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem marksDef (D : M) : Definable₂ (fun k u : M => Marks D k (bit u)) :=
  dp_and mapsDef (dp_and (segmentDef first) (dp_and (segmentDef lower)
    (dp_and (segmentDef upper) (dp_and (movesDef D) (dp_and storeDef readAtDef)))))

#print axioms marksDef
end LTF.TOPJOIN

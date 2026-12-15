import LTF.DESCENT.Adjacent

/-! Transfer coded environments. An assignment may be nonstandard.
Recursion takes place in the PA model on the actual list code. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.DESCENT.World (unionBody powerBody sliceBody premise imageBody)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

open LTF.H6.Diagonal (Lookup)
open Naming (raiseDT)
variable {ι : X → Y}

/-- The cross-level graph on raw labels. The missing tail has
default label 1 on both sides. -/
structure LabelMap (L : World M X) (U : World M Y) (ι : X → Y) : Prop where
  cross : Definable₂ (fun u v => U.read v = ι (L.read u))
  base : U.read (num 1) = ι (L.read (num 1))

namespace LabelMap
variable (m : LabelMap L U ι)
include m

theorem relatedDef {k : Nat} {a b : (Fin k → M) → M} (ha : DT a) (hb : DT b) :
    DP (fun ρ => Related L U ι (a ρ) (b ρ)) := by
  have read (e f i : M) : U.value f i = ι (L.value e i) ↔
      ∃ u v, Lookup e i u ∧ Lookup f i v ∧ U.read v = ι (L.read u) := by
    constructor
    · obtain ⟨u,p⟩ := Diagonal.existsLookup e i
      obtain ⟨v,q⟩ := Diagonal.existsLookup f i
      rw [L.ofLookup p,U.ofLookup q]
      exact fun h => ⟨_,_,p,q,h⟩
    rintro ⟨u,v,p,q,r⟩
    rw [L.ofLookup p,U.ofLookup q,r]
  simp only [Related,read]
  apply dp_all
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (raiseDT (raiseDT (raiseDT ha))) (dt_var _) (dt_var _)
  apply dp_and
  · exact Assignment.dpLookup (raiseDT (raiseDT (raiseDT hb))) (dt_var _) (dt_var _)
  apply app₂ m.cross <;> apply dt_var

theorem transport (e : M) : ∃ f, Related L U ι e f := by
  let P := fun u => ∃ v, Related L U ι u v
  have defn : Definable P := by
    unfold Definable P
    apply dp_ex
    apply m.relatedDef <;> apply dt_var
  change P e
  apply strong_induction_on e defn
  intro u ih
  rcases H.zero_or_pair u with rfl | ⟨x,t,rfl⟩
  · refine ⟨num 0,fun i => ?_⟩
    rw [U.ofLookup (Assignment.nilValue i),L.ofLookup (Assignment.nilValue i),m.base]
  obtain ⟨v,r⟩ := ih t (snd_lt_pair x t)
  let y := U.quote (ι (L.read x))
  refine ⟨pair y v,fun i => ?_⟩
  rcases zero_or_succ i with rfl | ⟨k,rfl⟩
  · rw [L.ofLookup (Assignment.first x t),U.ofLookup (Assignment.first y v)]
    exact U.read_quote _
  obtain ⟨a,p⟩ := Diagonal.existsLookup t k
  obtain ⟨b,q⟩ := Diagonal.existsLookup v k
  rw [L.ofLookup ((Assignment.tail x t k a).mpr p),U.ofLookup ((Assignment.tail y v k b).mpr q),
    ← L.ofLookup p,← U.ofLookup q]
  exact r k

end LabelMap
end LTF.DESCENT

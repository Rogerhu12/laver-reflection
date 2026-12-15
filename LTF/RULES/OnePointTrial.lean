import LTF.RULES.OnePointOriginal

/-! Numerical reserves of the same selected trial. The original local
context supplies its count and its actual checked 33-field realization.
No field is replaced and no additional trial is chosen. -/
namespace LTF.RULES.OnePoint.Original
open LTF.A.Model
open Laver.Arith (Proof)
open LTF.D.Internal.Supply (slots)
variable {M : Type} [Ops M] [IsPA M]

theorem originalCount (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    rho 2 = add (add (rho 3) (num 323)) (add (rho 5) (rho 4)) := by
  have count : Proof (H6.Time.localCtx p) H6.Time.enough.lift.lift :=
    (H6.Time.finalAt p).fst
  exact soundCtx count rho ctx

theorem countLower (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    le (add Bounds.proofLimit (num 323)) (rho 2) := by
  rw [originalCount p rho ctx]
  exact le_trans (add_le_add_right (localBound p rho ctx) (num 323))
    (le_add_right ..)

theorem hostBelowCount (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    lt (rho 3) (rho 2) := by
  rw [originalCount p rho ctx]
  exact lt_of_lt_of_le
    (lt_add_of_pos_right (rho 3) (num_lt.mpr (by decide : 0 < 323)))
    (le_add_right ..)

theorem originalFields (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    ∃ eta : Fin 33 → M, sat eta slots.checked ∧
      eta 31 = rho 1 ∧ eta 32 = rho 2 ∧
      lt (rho 2) (eta 27) ∧
      le (add Bounds.proofLimit (num 323)) (rho 2) ∧
      lt (add Bounds.proofLimit (num 323)) (eta 27) := by
  have trial : Proof (H6.Time.localCtx p) I.Trial.atTriple.lift :=
    (H6.Time.finalAt p).snd.fst.fst
  have checked := soundCtx trial rho ctx
  change sat rho D.Internal.Supply.trial5.lift at checked
  rw [Laver.Arith.Form.lift,sat_sub,D.Internal.Supply.trial5,sat_sub,
    D.Internal.Supply.trial4,sat_sub,D.Internal.Supply.trial3,
    D.Internal.Supply.pad,sat_sub,D.Internal.Supply.trial] at checked
  obtain ⟨eta,ok,old⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ checked
  have count : eta 32 = rho 2 := old 1
  have facts := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [D.Internal.Supply.Fields.facts,sat_and] at facts
  have high : lt (eta 32) (eta 27) := facts.1.2.1
  rw [count] at high
  have lower := countLower p rho ctx
  exact ⟨eta,ok,old 0,count,high,lower,lt_of_le_of_lt lower high⟩

#print axioms countLower
#print axioms originalFields
end LTF.RULES.OnePoint.Original

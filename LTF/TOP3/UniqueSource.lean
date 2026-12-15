import LTF.TOP3.UniqueLaw
import LTF.TOP3.SeparationOpen
import LTF.TOP3.RunScheme

/-! Literal source of the replacement test in the arithmetic
certificate program, including all four bound-variable indices. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

open LTF.TOP3.Run LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.B.Raw.ZACode

noncomputable def extra (a : M) := add (width a) (num 4)
noncomputable def localBody (a : M) := conj (Names.holds (num 0) (input a)) a
noncomputable def precondition (a : M) := quant (num 0)
  (arrow (Names.holds (num 0) (input a)) (uniqueCode a (extra a)))
noncomputable def imageClause (a : M) := iffC (Names.holds (num 1) (output a))
  (existsC (num 0) (localBody a))
noncomputable def replacement (a : M) := quant (input a)
  (arrow (precondition a) (existsC (output a) (quant (num 1) (imageClause a))))

theorem eqEval (x y : Raw.A) (a : M) :
    eval (eqA x y) a = equal (eval x a) (eval y a) := by
  simp only [eqA,Raw.A.tag,Raw.A.list,atPair,atLit] <;> rfl

theorem uniqEval (a : M) : eval uniqA a = uniqueCode a (extra a) := by
  simp only [uniqA,exA,andA,allEval,negEval,impEval,eqEval,atAdd,atLit,atId] <;> rfl

theorem replacementEval (a : M) : eval replA a = replacement a := by
  simp only [replA,exA,andA,iffA,allEval,negEval,impEval,memEval,uniqEval,
    atAdd,atLit,atId] <;> rfl

theorem replacementChecked (ok : Runs (scheme 8 replA) (pair i j) (num 1)) :
    ∃ c, WF c ∧ j = eval closeA (replacement c) := by
  obtain ⟨c,w,q⟩ := schemeBody ok
  rw [replacementEval] at q
  exact ⟨c,w,q⟩

theorem extraNe (a : M) : extra a ≠ num 1 := by
  have h : lt (num 1) (extra a) :=
    lt_of_lt_of_le (num_lt.mpr (show 1 < 4 by decide)) (le_add_left ..)
  intro e
  rw [e] at h
  exact lt_irrefl _ h

theorem extraAbsent (good : WF a) : Absent (extra a) a :=
  above good (le_add_right ..)

#print axioms replacementChecked
#print axioms extraAbsent
end LTF.TOP3.Command.Heredity.Unique

import LTF.DESCENT.RepairWF

/-! The fold respects each constructor on arbitrary arguments.
A second internal induction proves that every formula stays fixed. -/
namespace LTF.DESCENT.Repair
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree LTF.RULES.RawAccess LTF.RULES.RawRun
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

theorem node {n i j : M} (nz : n ≠ num 0) (l : RawFold.Left n i)
    (r : RawFold.Right n j) :
    Runs step (frame (num 0) n (grow i) (grow j)) (grow n) := by
  obtain ⟨a,b,u,v,ha,hb,p,q,h⟩ := (graph n).node nz
  rw [RawRun.unique ha l] at p
  rw [RawRun.unique hb r] at q
  rwa [p.unique (graph i),q.unique (graph j)] at h

theorem positive {x y : M} : pair x y ≠ num 0 := by
  intro h
  have e := pair_pos x y
  rw [h] at e
  exact not_lt_zero _ e

theorem atomStep (k : Nat) (i j : M) :
    Runs step (frame (num 0) (atom k i j) (grow i) (grow j)) (grow (atom k i j)) :=
  node positive (atomLeft k i j) (atomRight k i j)

theorem atomHead (k : Nat) (i j : M) :
    Runs nodeP.hd (frame (num 0) (atom k i j) (grow i) (grow j)) (num k) :=
  head (frameNode _ _ _ _)

theorem eqOp (i j : M) : code (equal i j) = equal i j := by
  have root := frameNode (num 0) (equal i j) (grow i) (grow j)
  have h := mux0 (atomHead 0 i j) (atomStep 0 i j)
  have m := two 0 (RawFold.leftFrom root (atomLeft 0 i j))
    (RawFold.rightFrom root (atomRight 0 i j))
  exact (congrArg padded (RawRun.unique h m)).trans (keep (wfEqIntro _ _))

theorem memOp (i j : M) : code (member i j) = member i j := by
  have root := frameNode (num 0) (member i j) (grow i) (grow j)
  have h := mux1 (atomHead 1 i j) (atomStep 1 i j)
  have m := two 1 (RawFold.leftFrom root (atomLeft 1 i j))
    (RawFold.rightFrom root (atomRight 1 i j))
  exact (congrArg padded (RawRun.unique h m)).trans (keep (wfMemIntro _ _))

theorem negOp (i : M) : code (negCode i) = negCode (code i) := by
  have nz : negCode i ≠ num 0 := positive
  have h := node nz (negLeft i) (negRight i)
  have k := head (frameNode (num 0) (negCode i) (grow i) (grow (num 0)))
  have m := RawTree.one 2 (padRun (frameFirst (num 0) (negCode i) (grow i) (grow (num 0))))
  exact (congrArg padded (RawRun.unique (mux2 k h) m)).trans (keep (wfNegIntro (formed i)))

theorem impOp (i j : M) : code (arrow i j) = arrow (code i) (code j) := by
  have h := mux3 (atomHead 3 i j) (atomStep 3 i j)
  have m := two 3 (padRun (frameFirst (num 0) (arrow i j) (grow i) (grow j)))
    (padRun (frameSecond (num 0) (arrow i j) (grow i) (grow j)))
  exact (congrArg padded (RawRun.unique h m)).trans
    (keep (wfImpIntro (formed i) (formed j)))

theorem allOp (i j : M) : code (each i j) = each i (code j) := by
  have root := frameNode (num 0) (each i j) (grow i) (grow j)
  have h := mux4 (atomHead 4 i j) (atomStep 4 i j)
  have m := two 4 (RawFold.leftFrom root (atomLeft 4 i j))
    (padRun (frameSecond (num 0) (each i j) (grow i) (grow j)))
  exact (congrArg padded (RawRun.unique h m)).trans (keep (wfAllIntro i (formed j)))

theorem sameCode {p : M} (h : WF p) : code p = p := by
  have d : Definable (fun x : M => code x = x) :=
    by
      unfold Definable
      apply app₂ (defined (M := M)) <;> apply dt_var
  apply onFormula _ d eqOp memOp _ _ _ h
  · intro a _ ih
    rw [negOp,ih]
  · intro a b _ _ ih jh
    rw [impOp,ih,jh]
  · intro i a _ ih
    rw [allOp,ih]

end LTF.DESCENT.Repair

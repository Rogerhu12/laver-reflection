import LTF.TOPQUOT.Program

/-! The arithmetic fold follows DESCENT.Repair. Both atomic programs
read the original indices. Only formula children are translated. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree LTF.RULES.RawAccess LTF.RULES.RawRun
open LTF.LA2.Checker (WF)
open LTF.DESCENT LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

structure Language where
  eqTest : Binary
  memTest : Binary

namespace Language
variable (T : Language)

def step : A :=
  let l := left nodeP
  let r := right nodeP
  mux nodeP.hd (T.eqTest.program l r) (T.memTest.program l r)
    (.tag 2 [firstP]) (.tag 3 [firstP,secondP]) (.tag 4 [l,secondP])

def fold := A.foldP (.lit 0) A.id T.step

noncomputable def code (p : M) : M := Classical.choose (RawRun.total T.fold p)

theorem computes (p : M) : Runs T.fold p (T.code p) :=
  Classical.choose_spec (RawRun.total T.fold p)

theorem graph (p : M) : RawFold.Graph T.step (num 0) p (T.code p) :=
  RawFold.Graph.fromRun (show Runs (.lit 0) p (num 0) from rfl)
    (show Runs A.id p p from rfl) (T.computes p)

theorem defined : Definable₂ (fun p q : M => T.code p = q) := by
  have h (p q : M) : T.code p = q ↔ Runs T.fold p q := by
    have r := T.computes p
    exact ⟨fun e => e ▸ r,RawRun.unique r⟩
  simp only [h]
  exact RawRec.runDef _

theorem node {n i j : M} (nz : n ≠ num 0) (l : RawFold.Left n i)
    (r : RawFold.Right n j) :
    Runs T.step (frame (num 0) n (T.code i) (T.code j)) (T.code n) := by
  obtain ⟨a,b,u,v,ha,hb,p,q,h⟩ := (T.graph n).node nz
  rw [RawRun.unique ha l] at p
  rw [RawRun.unique hb r] at q
  rwa [p.unique (T.graph i),q.unique (T.graph j)] at h

theorem atomStep (k : Nat) (i j : M) :
    Runs T.step (frame (num 0) (atom k i j) (T.code i) (T.code j)) (T.code (atom k i j)) :=
  T.node Repair.positive (atomLeft k i j) (atomRight k i j)

theorem atomHead (k : Nat) (i j : M) :
    Runs nodeP.hd (frame (num 0) (atom k i j) (T.code i) (T.code j)) (num k) :=
  head (frameNode _ _ _ _)

end Language
end LTF.TOPQUOT

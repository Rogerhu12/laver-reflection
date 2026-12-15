import LTF.DESCENT.InitialZF

/-! Totalize the formula operations for use under arbitrary raw
inputs. This auxiliary fold preserves the constructors and agrees
with the identity on well-formed inputs. The checker is unchanged. -/
namespace LTF.DESCENT.Repair
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree LTF.RULES.RawAccess LTF.RULES.RawRun
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

def pad (a : A) : A := .ite a (.lit 0) (.tag 0 [.lit 0,.lit 0]) a

noncomputable def padded (u : M) := by
  classical
  exact if u = num 0 then equal (num 0) (num 0) else u

omit [IsPA M] in
theorem nonzero {u : M} (h : u ≠ num 0) : padded u = u := by
  simp [padded,h]

theorem keep {u : M} (w : WF u) : padded u = u := nonzero (wfNe w)

theorem padRun {a : A} {x u : M} (h : Runs a x u) : Runs (pad a) x (padded u) := by
  have z : Runs (.lit 0) x (num 0) := rfl
  apply ifIff.mpr
  refine ⟨u,h,num 0,z,?_⟩
  by_cases p : u = num 0
  · exact .inl ⟨p,by simpa only [padded,ite_eq_left p] using two 0 z z⟩
  exact .inr ⟨p,by rwa [nonzero p]⟩

def step : A :=
  let l := left nodeP
  let r := right nodeP
  let x := pad firstP
  let y := pad secondP
  mux nodeP.hd (.tag 0 [l,r]) (.tag 1 [l,r]) (.tag 2 [x])
    (.tag 3 [x,y]) (.tag 4 [l,y])

def fold := A.foldP (.lit 0) A.id step

noncomputable def grow (p : M) : M := Classical.choose (RawRun.total fold p)
noncomputable def code (p : M) : M := padded (grow p)

theorem computes (p : M) : Runs fold p (grow p) := Classical.choose_spec (RawRun.total fold p)

theorem graph (p : M) : RawFold.Graph step (num 0) p (grow p) :=
  RawFold.Graph.fromRun (show Runs (.lit 0) p (num 0) from rfl)
    (show Runs A.id p p from rfl) (computes p)

theorem defined : Definable₂ (fun p q : M => code p = q) := by
  have h (p q : M) : code p = q ↔ Runs (pad fold) p q := by
    have r : Runs (pad fold) p (code p) := padRun (computes p)
    exact ⟨fun e => e ▸ r,RawRun.unique r⟩
  simp only [h]
  exact RawRec.runDef _

theorem invariantDef : Definable₂ (fun _ y : M => WF (padded y)) := by
  have h (y : M) : WF (padded y) ↔ ∃ v, Runs (pad A.id) y v ∧ WF v := by
    have r := padRun (show Runs A.id y y from rfl)
    exact ⟨fun a => ⟨_,r,a⟩,fun ⟨v,s,b⟩ => (RawRun.unique s r) ▸ b⟩
  simp only [h]
  unfold Definable₂ WF
  apply dp_ex
  apply dp_and
  · apply app₂ (RawRec.runDef _) <;> apply dt_var
  exact app₂ (RawRec.runDef _) (dt_var _) (dt_const _)

end LTF.DESCENT.Repair

import LTF.DESCENT.Image
import LTF.B.Sound

/-! Read the two literal forms at a given argument. The standard
comparison here is used only for the fixed clauses of ZF. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}
open LTF.B.Fm (Holds setAt)

noncomputable def env (e : M) (i : Nat) := w.value e (num i)

theorem changeAt (e : M) (i : Nat) (x : X) :
    w.env (w.put e (num i) x) = setAt (w.env e) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [env,setAt]
  simp only [setAt,h,ite_false,env]
  exact w.other _ _ (fun eq => h (num_inj.mp eq))

theorem standard (f : B.Fm) (e : M) :
    w.holds (num f.code) e ↔ Holds w.mem (w.env e) f := by
  induction f generalizing e with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,numCons]
    exact w.eqAt (num i) (num j) e
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,numCons]
    exact w.memAt (num i) (num j) e
  | neg a h =>
    simp only [B.Fm.code,B.node,B.encList,numCons]
    exact (w.negAt _ e).trans (not_congr (h e))
  | imp a b h k =>
    simp only [B.Fm.code,B.node,B.encList,numCons]
    exact (w.impAt _ _ e).trans (imp_congr (h e) (k e))
  | all i a h =>
    simp only [B.Fm.code,B.node,B.encList,numCons,B.Fm.Holds]
    apply (w.allAt (num i) (num a.code) e).trans
    apply forall_congr'
    intro x
    rw [h,w.changeAt]

def unionBody := B.ZFHelpers.exF 1 (.all 2
  (B.ZFHelpers.iffF (.mem 2 1) (B.ZFHelpers.exF 3
    (B.ZFHelpers.andF (.mem 3 0) (.mem 2 3)))))

def powerBody := B.ZFHelpers.exF 1 (.all 2
  (B.ZFHelpers.iffF (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0)))))

theorem unionAt (e : M) (a : X) :
    w.holds (num unionBody.code) (w.put e (num 0) a) ↔
      G.Row w.mem (fun x => ∃ t, w.mem t a ∧ w.mem x t) := by
  rw [w.standard,w.changeAt]
  simp [unionBody,B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.Holds,setAt,G.Row]

theorem powerAt (e : M) (a : X) :
    w.holds (num powerBody.code) (w.put e (num 0) a) ↔
      G.Row w.mem (fun x => G.Sub w.mem x a) := by
  rw [w.standard,w.changeAt]
  simp [powerBody,B.holds_exF,B.holds_iffF,B.Fm.Holds,setAt,G.Row,G.Sub]

theorem literally (f : B.Fm) (e : M) :
    w.holds (num (B.Fm.all 0 f).code) e ↔
    ∀ a, w.holds (num f.code) (w.put e (num 0) a) := by
  simp only [B.Fm.code,B.node,B.encList,numCons]
  exact w.allAt _ _ _

end LTF.DESCENT.World

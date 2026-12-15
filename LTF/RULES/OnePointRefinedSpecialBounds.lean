import LTF.RULES.OnePointRefinedBounds
import LTF.I.ReferenceHorn
import LTF.I.Lines

/-! The special translation contains its actual fixed period template.
Its output bound does not assume a standard model, a correct register
state, or the truth of the period sentence. -/
namespace LTF.RULES.OnePoint.RefinedSpecialBounds
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Internal LTF.I.Translate.Internal
open Laver.Arith (Term Form)
variable {M : Type} [Ops M] [IsPA M]

private theorem existentialDepth (a : Form 2) :
    15 ≤ Bounds.depth (B.translate (.ex a)) := by
  change 15 ≤
    max (Bounds.depth (B.ArithGraph.natural (m := 2) 1).body)
      (Bounds.depth (B.ArithGraph.formula (.neg a)
        (B.ArithGraph.extend (id : Fin 1 → Fin 1))).body) + 1 + 1 + 1
  have lower : 15 ≤ Bounds.depth (B.ArithGraph.natural (m := 2) 1).body := by decide
  omega

theorem sigmaBodyLarge :
    le (RefinedBounds.limit : M) (num B.sigmaHat.body.code) := by
  have deep : 15 ≤ Bounds.depth B.sigmaHat.body := by
    change 15 ≤ Bounds.depth (B.translate (.ex (.ex Laver.Arith.matrix.toForm)))
    exact existentialDepth _
  exact le_trans (Bounds.towerMono deep) (Bounds.literalDepth B.sigmaHat.body)

private def packed (x a b : M) :=
  unary 2 (bin 4 x (bin 3 a (unary 2 b)))

private theorem packedBody (x a b : M) : lt b (packed x a b) :=
  lt_trans (Bounds.unaryChild 2 b)
    (lt_trans (Bounds.rightChild 3 a _)
      (lt_trans (Bounds.rightChild 4 x _) (Bounds.unaryChild 2 _)))

private theorem packedLiteral (x : Nat) (a b : B.Fm) :
    (num (B.pack x a b).code : M) = packed (num x) (num a.code) (num b.code) := by
  simp only [B.pack,B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

private theorem packedExpr {n : Nat} (rho : Fin n → M)
    (registers : Registers n) (s : B.Unary) :
    val rho (expr registers (B.X.goal s)) =
      packed (num 0) (val rho (registers.num 0)) (num s.body.code) := by
  simp only [B.X.goal,B.X.ex,expr,nodeT,listT,valPair,val]
  rfl

theorem zeroLarge : le (RefinedBounds.limit : M) (num (B.sigmaCode 0)) := by
  change le RefinedBounds.limit (num (B.pack 0 (B.nm 0 0) B.sigmaHat.body).code)
  rw [packedLiteral]
  exact le_trans sigmaBodyLarge (le_of_lt (packedBody _ _ _))

theorem goalLarge (rho : Fin 9 → M) :
    le RefinedBounds.limit (val rho (expr Circuit.regs (B.X.goal B.sigmaHat))) := by
  rw [packedExpr]
  exact le_trans sigmaBodyLarge (le_of_lt (packedBody _ _ _))

theorem graphLarge {n : Nat} (rho : Fin n → M) (k q : Term n)
    (graph : sat rho (I.SigmaGraph.graph k q)) :
    le RefinedBounds.limit (val rho q) := by
  by_cases initial : sat rho (I.SigmaGraph.zero k q)
  · have output : val rho q = num (B.sigmaCode 0) :=
      ((sat_and ..).mp initial).2
    rw [output]
    exact zeroLarge
  · change (¬ sat rho (I.SigmaGraph.zero k q) →
      sat rho (.ex (I.SigmaGraph.succ k.lift q.lift (.var 0)))) at graph
    obtain ⟨j,step⟩ := (sat_ex ..).mp (graph initial)
    rw [I.SigmaGraph.succ,sat_and] at step
    obtain ⟨eta,old,state⟩ := I.References.bindEx (ext j rho) 9 _ step.2
    rw [I.SigmaGraph.state,sat_and] at state
    have output := state.2
    change val eta (upN 9 q.lift) =
      val eta ((expr Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9)) at output
    have lower : le RefinedBounds.limit
        (val eta ((expr Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9))) := by
      rw [val_sub]
      exact goalLarge _
    rw [← output,old q.lift,val_lift] at lower
    exact lower

theorem specialLarge {n : Nat} (rho : Fin n → M) (r q : Term n)
    (special : sat rho (I.Translation.special r q)) :
    le RefinedBounds.limit (val rho q) := by
  rw [I.Translation.special,sat_ex] at special
  obtain ⟨k,data⟩ := special
  have graph := ((sat_and ..).mp data).2
  have bound := graphLarge (ext k rho) (.var 0) q.lift graph
  simpa only [val_lift] using bound

/-- The small-output case selects the actual ordinary branch of the
unchanged endpoint translation. -/
theorem ordinaryOfSmall {r q : M}
    (translated : sat (ext r (ext q Fin.elim0)) I.fixedBackend.translate)
    (small : lt q RefinedBounds.limit) :
    sat (ext r (ext q Fin.elim0)) I.Translate.ordinary := by
  let rho : Fin 2 → M := ext r (ext q Fin.elim0)
  change sat rho (I.Translation.select I.Translate.ordinary (.var 0) (.var 1))
    at translated
  rw [I.Translation.select,sat,sat,sat_and] at translated
  have absent : ¬ sat rho (I.Translation.special (.var 0) (.var 1)) := by
    intro special
    exact not_lt_of_le (specialLarge rho (.var 0) (.var 1) special) small
  exact (I.Lines.binary rho I.Translate.ordinary (.var 0) (.var 1)).mp
    (translated absent).2

#print axioms graphLarge
#print axioms ordinaryOfSmall
end LTF.RULES.OnePoint.RefinedSpecialBounds

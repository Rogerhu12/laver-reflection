import LTF.DESCENT.World
import LTF.DESCENT.Coincidence
import LTF.RULES.RawSafe

/-! Substitution on coded assignments. A comparison uses values of
names, so a change of representative inside an equality class is harmless.
Only the comparison, not a global choice function on the quotient, needs
to be definable for induction. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.RULES LTF.RULES.RawTree
open LTF.LA2.Checker (WF Subst Safe)
open LTF.H6.Diagonal (atom)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {x y i j e f c d : M}

def Replaced (w : World M X) (x y e f : M) :=
  w.value f x = w.value e y ∧ ∀ j, j ≠ x → w.value f j = w.value e j

theorem replaced (e x y : M) : w.Replaced x y e (w.put e x (w.value e y)) :=
  ⟨w.here _ _ _,fun _ h => w.other _ _ h⟩

namespace Replaced
variable {w}

theorem index (r : w.Replaced x y e f) (h : Replacement.changeIndex x y i j) :
    w.value f i = w.value e j := by
  rcases h with ⟨rfl,rfl⟩|⟨h,rfl⟩
  · exact r.1
  exact r.2 _ h

theorem both (r : w.Replaced x y e f) (hx : i ≠ x) (hy : i ≠ y) (u : X) :
    w.Replaced x y (w.put e i u) (w.put f i u) := by
  constructor
  · rw [w.other _ _ (Ne.symm hx),w.other _ _ (Ne.symm hy),r.1]
  intro j hj
  by_cases k : j = i
  · subst j
    rw [w.here,w.here]
  rw [w.other _ _ k,w.other _ _ k,r.2 j hj]

theorem off (r : w.Replaced x y e f) (h : WF c) (abs : ¬ Occurs x c) (i : M) (u : X) :
    w.holds c (w.put f i u) ↔ w.holds c (w.put e i u) := by
  apply w.agree h
  intro j hj
  by_cases k : j = i
  · subst j
    rw [w.here,w.here]
  have ne : j ≠ x := fun eq => abs (eq ▸ hj)
  rw [w.other _ _ k,w.other _ _ k,r.2 j ne]

end Replaced

def SubLaw (w : World M X) (x y c : M) :=
  ∀ d e f, Safe x y c → Subst x y c d → w.Replaced x y e f →
    (w.holds d e ↔ w.holds c f)

theorem subDef (x y : M) : Definable (w.SubLaw x y) := by
  unfold Definable SubLaw Safe Subst
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₂ (RawRec.runDef _) <;>
      repeat' first | apply dt_const | apply dt_var | apply dt_pair
  apply dp_imp
  · apply app₂ (RawRec.runDef _) <;>
      repeat' first | apply dt_const | apply dt_var | apply dt_pair
  apply dp_imp
  · unfold Replaced
    apply dp_and
    · apply w.dpSame <;> definable
    apply dp_all
    apply dp_imp
    · unfold Ne
      definable
    apply w.dpSame <;> definable
  apply dp_iff <;> apply app₂ w.defined <;> apply dt_var

theorem under (wa : WF c) (ih : w.SubLaw x y c) :
    w.SubLaw x y (atom 4 i c) := by
  intro d e f safe sub r
  rcases substAll sub with ⟨rfl,rfl⟩|⟨hx,t,child,rfl⟩
  · rw [w.allAt,w.allAt]
    apply forall_congr'
    intro u
    apply w.agree wa
    intro k _
    by_cases b : k = i
    · subst k
      rw [w.here,w.here]
    rw [w.other _ _ b,w.other _ _ b,r.2 _ b]
  have next := (safeAll safe).resolve_left hx
  rw [w.allAt,w.allAt]
  apply forall_congr'
  intro u
  rcases next.2.2 with ne|abs
  · exact ih t _ _ next.2.1 child (r.both hx ne u)
  have old := w.replaced (w.put e i u) x y
  exact (ih t _ _ next.2.1 child old).trans
    ((w.ignore wa (absentOfNotFree abs) _ _).trans (r.off wa abs i u).symm)

theorem substitute (h : WF c) (s : Safe x y c) (u : Subst x y c d)
    (r : w.Replaced x y e f) : w.holds d e ↔ w.holds c f := by
  suffices w.SubLaw x y c from this d e f s u r
  apply onFormula _ (w.subDef x y) _ _ _ _ _ h
  · intro i j d e f _ sub k
    obtain ⟨p,q,hp,hq,rfl⟩ := substEq sub
    rw [w.eqAt,w.eqAt,k.index hp,k.index hq]
  · intro i j d e f _ sub k
    obtain ⟨p,q,hp,hq,rfl⟩ := substMem sub
    rw [w.memAt,w.memAt,k.index hp,k.index hq]
  · intro a _ ih d e f safe sub k
    obtain ⟨p,hp,rfl⟩ := substNeg sub
    rw [w.negAt,w.negAt,ih p e f (safeNeg safe) hp k]
  · intro a b _ _ ih jh d e f safe sub k
    obtain ⟨p,q,hp,hq,rfl⟩ := substImp sub
    obtain ⟨m,n⟩ := safeImp safe
    rw [w.impAt,w.impAt,ih p e f m hp k,jh q e f n hq k]
  exact fun _ _ wa ih => w.under wa ih

end LTF.DESCENT.World

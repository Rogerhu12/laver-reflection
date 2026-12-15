import LTF.DESCENT.Substitution
import LTF.RULES.RawCatalogue

/-! All logical origins on the adjacent reading. For the two emitted
quantifier axioms, use formation and actual absence from the checked
register tickets, not the template's syntactic occurrence flag. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (Safe Subst Absent)
open LTF.I.References (Checked)
variable {x y c d : M}

theorem identity (h : WF p) (e i : M) :
    w.holds p (w.put e i (w.value e i)) ↔ w.holds p e := by
  apply w.agree h
  intro j _
  by_cases ne : j = i
  · subst j
    rw [w.here]
  exact w.other _ _ ne

theorem constant (p q : M) : w.Valid (arrow p (arrow q p)) := by
  intro e
  rw [w.impAt,w.impAt]
  exact fun h _ => h

theorem distribute (p q r : M) : w.Valid (arrow (arrow p (arrow q r))
    (arrow (arrow p q) (arrow p r))) := by
  intro e
  simp only [w.impAt]
  exact fun h f g => h g (f g)

theorem contra (p q : M) : w.Valid (arrow (arrow (negCode q) (negCode p)) (arrow p q)) := by
  intro e
  simp only [w.impAt,w.negAt]
  exact fun h a => Classical.byContradiction fun b => h b a

theorem inst (h : WF p) (safe : Safe x y p) (sub : Subst x y p c) :
    w.Valid (arrow (each x p) c) := by
  intro e
  rw [w.impAt,w.allAt,w.substitute h safe sub (w.replaced e x y)]
  exact fun all => all _

theorem selfInst (h : WF p) (x : M) : w.Valid (arrow (each x p) p) := by
  intro e
  rw [w.impAt,w.allAt]
  exact fun all => (w.identity h e x).mp (all _)

theorem dist (h : WF p) (abs : Absent x p) (q : M) :
    w.Valid (arrow (each x (arrow p q)) (arrow p (each x q))) := by
  intro e
  simp only [w.impAt,w.allAt]
  exact fun all a t => all t ((w.ignore h abs e t).mpr a)

theorem congr (h : WF p) (safe : Safe x y p) (sub : Subst x y p c) :
    w.Valid (arrow (equal x y) (arrow p c)) := by
  intro e
  rw [w.impAt,w.eqAt,w.impAt,w.substitute h safe sub (w.replaced e x y)]
  intro eq
  rw [← eq,w.identity h e x]
  exact id

theorem direct (h : LA2.Checker.Cases z c) : w.Valid c := by
  cases h with
  | k a b _ _ => exact w.constant a b
  | s a b c _ _ _ => exact w.distribute a b c
  | contra a b _ _ => exact w.contra a b
  | inst _ _ _ _ wf s u => exact w.inst wf s u
  | dist _ _ b wf _ f => exact w.dist wf f b
  | refl x => exact fun e => (w.eqAt x x e).mpr rfl
  | repl _ _ _ _ wf s u => exact w.congr wf s u

theorem compiled (h : RULES.RawCatalogue.Built z c) : w.Valid c := by
  cases h with
  | k a b => exact w.constant a b
  | s a b c => exact w.distribute a b c
  | contra a b => exact w.contra a b
  | selfInst x _ wf => exact w.selfInst wf x
  | dist _ _ b wf _ f => exact w.dist wf f b

theorem logical {t i a v u : M} (ok : Checked t c) (hi : lt i (num 7))
    (eq : t = row u (one 0 (pair i a)) v) : w.Valid c := by
  let ρ := ext c (ext t (fun _ : Fin 6 => num 0))
  have pr := (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  obtain ⟨_,h|h⟩ := RULES.RawCatalogue.source ρ pr u v i a hi eq
  · exact w.direct (LA2.Checker.splitLogical h)
  exact w.compiled h

end LTF.DESCENT.World

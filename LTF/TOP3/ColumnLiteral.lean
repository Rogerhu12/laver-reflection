import LTF.TOP3.ColumnTransport

/-! Freshness of a standard formula code in an arbitrary PA model.
For a compiled successor graph the inner register is needed only
when the variable is distinct from the binding variable. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}
open LTF.B (Fm nm nm_free succAt succAt_free)
open LTF.B.Internal (expr)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.TOP3.Register (Has enclose)
variable {c : Chain T h H l X}

def Independent (L : Series T h H l) (p : Finite P b) (d v x a : M) :=
  lt a d → Relates L (slots p d) v (Off d b x) a a

private theorem wfLiteral (a : Fm) : WF (num a.code : M) :=
  (satGraph (M := M) Fin.elim0 B.Raw.wf (.num a.code) (.num 1)).mp
    (sound (B.Raw.wf.ground (B.Raw.wf_code a)) Fin.elim0)

private theorem absentLiteral {i : Nat} {a : Fm} (q : a.free i = false) :
    Absent (num i : M) (num a.code) := by
  have eq : B.Raw.free.run (B.cons i a.code) = 0 := by
    rw [B.Raw.free_code,q] <;> rfl
  have r := (satGraph (M := M) Fin.elim0 B.Raw.free (.num (B.cons i a.code)) (.num 0)).mp
    (sound (B.Raw.free.ground eq) Fin.elim0)
  change Runs B.Raw.free (num (B.cons i a.code) : M) (num 0) at r
  rw [numCons] at r
  exact r

section
variable {read : M → M → Prop}
variable (g : Command.Good c.series (edit p d) read v d)
  (hd : lt d H)
  (evidence : ByValue c.series p d v)
include g hd evidence

theorem literalBy {i : Nat} {a : Fm} (q : a.free i = false) :
    Independent c.series p d v (num i) (num a.code) :=
  fun h => noMentionBy g hd evidence _ _ h (wfLiteral a) (Run.quiet (absentLiteral q))

omit evidence in
theorem indNegBy (u : Independent c.series p d v x a) :
    Independent c.series p d v x (opposite a) :=
  fun h => Relates.flip g hd (carryOff p d x) h h (u (lt_trans (Height.negSmall _) h))

omit evidence in
theorem indImpBy (u : Independent c.series p d v x a) (w : Independent c.series p d v x y) :
    Independent c.series p d v x (arrow a y) :=
  fun h => Relates.imply g hd (carryOff p d x) h h (u (argL h)) (w (argR h))

omit evidence in
theorem indBindBy (w : M) (u : x ≠ w → Independent c.series p d v x a) :
    Independent c.series p d v x (quant w a) := by
  intro h
  by_cases e : x = w
  · subst w
    exact underShadow g hd h
  exact underOff g hd h (u e (subLow h))

theorem successorBy {i z j : Nat} (fresh : z ≠ j)
    (use : z ≠ i → Independent c.series p d v (num z) a) :
    Independent c.series p d v (num z) (enclose i a (num (succAt i j).code)) := by
  apply indNegBy g hd
  apply indBindBy g hd
  intro n
  have ne : z ≠ i := fun e => n (congrArg num e)
  exact indImpBy g hd (use ne) (indNegBy g hd (literalBy g hd evidence (succAt_free ne fresh)))

end

variable (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
  (hd : lt d H)
include g hd

theorem literal {i : Nat} {a : Fm} (q : a.free i = false) :
    Independent c.series p d v (num i) (num a.code) :=
  literalBy g hd (byValue g) q

theorem indNeg (u : Independent c.series p d v x a) :
    Independent c.series p d v x (opposite a) :=
  indNegBy g hd u

theorem indImp (u : Independent c.series p d v x a) (w : Independent c.series p d v x y) :
    Independent c.series p d v x (arrow a y) :=
  indImpBy g hd u w

theorem indBind (w : M) (u : x ≠ w → Independent c.series p d v x a) :
    Independent c.series p d v x (quant w a) :=
  indBindBy g hd w u

theorem successor {i z j : Nat} (fresh : z ≠ j)
    (use : z ≠ i → Independent c.series p d v (num z) a) :
    Independent c.series p d v (num z) (enclose i a (num (succAt i j).code)) :=
  successorBy g hd (byValue g) fresh use

#print axioms literal
#print axioms successor
end LTF.TOP3.Command.Env

import LTF.TOP3.SquareTransfer
import LTF.TOP3.RelationApply
import LTF.TOP3.ColumnCompile
import LTF.TOP3.CommandPaid

/-! Substitution changes a single slot. A positive equality makes the
two assignments agree in the alphabet, at the very same time and
column. Both readings therefore use the original table. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

open LTF.I.References (Checked)
variable {α : Alphabet c.series p E A}
variable (g : Command.Good c.series (edit p d) (α.table d) v d) (hd : lt d H)
include g hd

theorem renameAt (hx : lt x d) (hy : lt y d) (ha : lt a d) (hu : lt u d)
    (he : lt (equal x y) d) (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u) :
    Substitutes (Test.top (Point.frame c.series (slots p d))) (edit p d).under
      (tests c.series (slots p d) v hd) x y a u := by
  intro w _ no
  have src : Good P d b (w.col (num 0)) w.arg := w.valid
  obtain ⟨e,ok,r⟩ := renamed p src hx hy
  let z : Point c.series (slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,ok⟩
  have neg := negativeAt (c := c) g hd (lookup g) ha hu wf safe sub w z rfl rfl r no
  refine ⟨z,⟨rfl,rfl,r.1.symm⟩,trivial,neg,?_⟩
  intro eq
  refine (align (α := α) g hd ha wf w z rfl rfl ?_).2.mpr neg
  intro i q t l k
  by_cases ne : i = x
  · subst i
    exact (eqSigns (α := α) g hd he w l ((r.2 t).mp k)).1.mp eq
  have same := src.unique l ((r.1 i ne t).mp k)
  subst t
  exact α.self (w.front.cut (succ_le_of_lt (lt_of_le_of_lt (zero_le _) hd))) (src.ok l)

theorem transport :
    Transport d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) (edit p d).under where
  raw := fun {x a} _ h w q => positiveOffBy g hd h
    (noMentionBy (c := c) g hd (lookup g) x a h w (Run.quiet q))
  compiled := fun ρ x a _ h q k => positiveOffBy g hd h
    (templateBy (c := c) g hd (lookup g) ρ k x a q h)
  rename := fun hx hy ha hu he w ok k => renameAt (α := α) g hd hx hy ha hu he w ok k

theorem terminal
    (logic : Logic d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) (edit p d).under)
    (zf : InitialCost d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) 7)
    (scheme : InitialCost d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) 8)
    (ok : Checked d q) {w z : Point c.series (slots p d)} (path : Point.Step d w z)
    (against : ∀ u, Point.Step q w u → (tests c.series (slots p d) v hd q).neg u) : False :=
  Command.terminal (w := w) (v := z) logic (transport (α := α) g hd) zf scheme ok path trivial against

#print axioms transport
#print axioms terminal
end LTF.TOP3.Command.Env.Square

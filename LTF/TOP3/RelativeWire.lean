import LTF.TOP3.RelativeLogic

/-! Full internal proof induction with the rank-one table. The two
nonlogical cases require the exact occurring checked row, with the
same price as in the original arithmetic output argument. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Down lowEq lowMem eqRead memRead)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {raw : M → M → M → Prop}
namespace Binary
open LTF.I.References LTF.B.HeadCheck LTF.B.Internal
variable {c : Chain T h H l X} {o q r : M}

private theorem sameInitialCost {v : M} (e : singleton q o = row x (one 0 y) v) : o = y := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj r).2).1

private theorem notFinalRule {v z : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) v) : False := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj r).1)

variable (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
  (hd : lt d H)
  (f : Logic d (Test.top (Point.frame c.series (slots p d)))
    (tests c.series (slots p d) v hd) (edit p d).under)
  (R : Rows P raw) (down : Down P raw) (hi : lt (S (num 0)) H)
  (zf : InitialCost d (Test.top (Point.frame c.series (slots p d)))
    (tests c.series (slots p d) v hd) 7)
  (scheme : InitialCost d (Test.top (Point.frame c.series (slots p d)))
    (tests c.series (slots p d) v hd) 8)
include g hd f R down hi zf scheme

theorem charged : Wire.Charged d
    (Command.Valid (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd)) := by
  intro q o hit ok
  let r := singleton q o
  have z : Head r := checkedHead (ext r (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have useHead (u : M) (tag : Head u) (e : singleton q o = u) :
      Command.Valid (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (Wire.price q o) q := by
    cases tag with
    | logic _ _ _ _ h =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w t path bad
      exact logical g hd f R down hi h hit ok path bad
    | zf _ _ a =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w t path bad
      exact zf q a hit ok path bad
    | scheme _ _ m =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w t path bad
      exact scheme q m hit ok path bad
    | mp _ _ _ _ _ => exact (notFinalRule (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (notFinalRule (k := 2) (by decide) e).elim
  intro w t path bad
  exact useHead r z rfl path bad

theorem terminal (ok : Checked d q)
    {w z : Point c.series (slots p d)} (path : Point.Step d w z)
    (against : ∀ y, Point.Step q w y → (tests c.series (slots p d) v hd q).neg y) :
    False := by
  obtain ⟨n,l,k⟩ := Wire.withOutput f.calculus.rules
    (charged g hd f R down hi zf scheme) (Segment.suffix (drops_start _)) ok
  rw [add_comm] at l
  obtain ⟨u,e,_⟩ := (Point.frame c.series (slots p d)).cut path l
  obtain ⟨y,a,t⟩ := Point.split e
  exact k t ⟨trivial,against y a⟩

#print axioms charged
#print axioms terminal
end Binary
end LTF.TOP3.Command.Env

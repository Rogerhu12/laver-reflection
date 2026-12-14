import LTF.TOP3.MatrixEquality
import LTF.TOP3.MatrixDispute
import LTF.TOP3.CommandFault

/-! Keep the original fixed and variable ZF programs separate from
the embedding program. Both separation and replacement still have
the outer tag 7. The two excluded literals come from the selected
host independently of this table. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


open LTF.I.References LTF.B.HeadCheck
open LTF.B.Raw.ZACode (fixed)
open Syntax (limit)
variable {q o : M}

def ZFTest (q z : M) :=
  Runs (fixed .ext) (pair z q) (num 1) ∨ Runs (fixed .empty) (pair z q) (num 1) ∨
  Runs (fixed .pair) (pair z q) (num 1) ∨ Runs (fixed .infinity) (pair z q) (num 1) ∨
  Runs (fixed .foundation) (pair z q) (num 1) ∨ ZF.Variable q z

def Remaining (q o : M) :=
  (∃ z, o = one 7 z ∧ ZFTest q z) ∨
    (∃ m, o = one 8 m ∧ Runs (LTF.B.Raw.instanceCode LTF.B.embedding) m q)

def StillOpen (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ Remaining q o ∧
    ∃ w z : state L p d, (walk L p d).Step (stages d) w z ∧ Negative B v q w

private theorem sameTag {m : M} (e : singleton q o = row x (one 0 y) m) : o = y := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj r).2).1

private theorem differentTag {m z : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) m) : False := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj r).1)

theorem lostNonlogical (c : Chain T h H l X)
    {I : Scale c.series E A (S (limit d))} (book : Book I U)
    (g : Lines c.series (edit p d) (atomAt c.series raw U d b) (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (r : LostOrigin c.series p d B v) : StillOpen c.series p d B v := by
  obtain ⟨q,o,hit,ok,w,z,path,sign⟩ := r
  refine ⟨q,o,hit,ok,?_,w,z,path,sign⟩
  let t := singleton q o
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have test (a : M) (tag : Head a) (e : singleton q o = a) : Remaining q o := by
    cases tag with
    | logic _ _ _ _ k =>
      have eq := sameTag e
      rw [eq] at hit ok
      exact ((logicalPaid (C := c) book g hi k hit ok).2 w z path sign).elim
    | zf _ _ b =>
      have eq := sameTag e
      rw [eq] at hit ok
      exact .inl ⟨b,eq,ZF.narrow none hit ok⟩
    | scheme _ _ m =>
      have eq := sameTag e
      rw [eq] at ok
      exact .inr ⟨m,eq,instanceRun ok⟩
    | mp _ _ _ _ _ => exact (differentTag (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (differentTag (k := 2) (by decide) e).elim
  exact test t h rfl

#print axioms lostNonlogical
end LTF.TOP3.Command.Age.Matrix
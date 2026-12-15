import LTF.GROWTH.Witness.Positions
import LTF.GROWTH.Input
import LTF.DESCENT.ArithmeticResult

/-! The additional finite readings. The original input and cutoff
may vary between samples, but the names for them are fixed throughout. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOPJOIN (shift slotA slotB)
open LTF.DESCENT.Readout

variable {M : Type} [Ops M] [IsPA M] {r k v u f b x t : M} {V F : M → Prop}

def leastName (j : M) := slotA (pick j)
def prevName (j : M) := slotB (pick j)

def minima (b : M) (R : M → M → Prop) (u x : M) :=
  ∀ j i n, lt j b → lt i b → lt (leastName j) b → lt (prevName j) b →
    J u i n → le n x → R i j →
    R (leastName j) j ∧ ∃ m a, J u (leastName j) m ∧ J u (prevName j) a ∧
      Precedes a m ∧ le m n

def extent (b : M) (R : M → M → Prop) (u t : M) :=
  (∀ i, lt i b → lt limit b → (R i limit ↔ ∃ n, J u i n ∧ lt n t)) ∧
  ∀ i n, lt i b → lt (shift i) b → lt (shift limit) b →
    J u i n → le n t → R (shift i) (shift limit)

structure Obstruction (M : Type) [Ops M] where
  fails : M → M → Prop
  defined : Definable₂ fails
  lower : ∀ {x u v}, lt u v → fails x v → fails x u

def valid (r : Obstruction M) (b : M) (R : M → M → Prop) (u : M) :=
  ∃ x t, lt x t ∧ r.fails x t ∧
    (lt source b → J u source x) ∧ extent b R u t ∧ minima b R u x

def Check (r : Obstruction M) (k : M) (V F : M → Prop) :=
  ∃ u, ∀ b, lt (budget b) k →
    Sample b (DESCENT.Trial.E V) (DESCENT.Trial.R V) (fun c e => F (pair c e)) u ∧
    valid r b (DESCENT.Trial.R V) u

def Observed (r : Obstruction M) (k : M) (V F : M → Prop) :=
  DESCENT.Digit.Forward k V ∧ DESCENT.Digit.Back k V ∧ Check r k V F

omit [IsPA M] in
private theorem minimaDef : Definable₄ (fun b v u x : M =>
    minima b (DESCENT.Trial.R (bit v)) u x) := by
  unfold Definable₄ minima DESCENT.Trial.R DESCENT.Trial.address
    leastName prevName slotA slotB pick Precedes le J S
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

omit [IsPA M] in
private theorem extentDef : Definable₄ (fun b v u t : M =>
    extent b (DESCENT.Trial.R (bit v)) u t) := by
  unfold Definable₄ extent DESCENT.Trial.R DESCENT.Trial.address shift le J
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

omit [IsPA M] in
theorem validDef (r : Obstruction M) :
    Definable₄ (fun b v u (_ : M) => valid r b (DESCENT.Trial.R (bit v)) u) := by
  unfold Definable₄ valid J
  repeat' first
    | apply app₄ minimaDef
    | apply app₄ extentDef
    | apply app₂ r.defined
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_not
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem checkDef (r : Obstruction M) : Definable₄ (fun k v f (_ : M) => Check r k (bit v) (bit f)) := by
  unfold Definable₄ Check budget rim
  apply dp_ex
  apply dp_all
  apply dp_imp
  · repeat' first | apply dp_lt | apply dt_pair | apply dt_var | apply dt_const
  exact dp_and (app₄ maskSample (dt_var 0) (dt_var 3) (dt_var 4) (dt_var 1))
    (app₄ (R := fun b v u (_ : M) => valid r b (DESCENT.Trial.R (bit v)) u)
      (validDef r) (dt_var 0) (dt_var 3) (dt_var 1) (dt_const (num 0)))

theorem observedDef (r : Obstruction M) :
    Definable₄ (fun k v f (_ : M) => Observed r k (bit v) (bit f)) :=
  dp_and (app₂ DESCENT.Digit.forwardDef (dt_var 0) (dt_var 1))
    (dp_and (app₂ DESCENT.Digit.backDef (dt_var 0) (dt_var 1)) (checkDef r))

#print axioms observedDef
end LTF.GROWTH.Witness

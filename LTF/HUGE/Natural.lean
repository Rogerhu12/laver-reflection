import LTF.HUGE.Uniform
import LTF.A.ArithmeticNum

/-! Embed an actual finite ZFC proof in an arbitrary PA model. The
numerals in this file code only the two fixed proofs. The indices of
the scheme instances will be supplied afterwards, in the PA model. -/
namespace LTF.HUGE.Finite
open Laver.Arith (Term Form Env)
open LTF.A.Model
open LTF.B.FromTape.Source
open Rows

scoped instance arithmetic : Ops Nat where
  num := id
  add := Nat.add
  mul := Nat.mul
  pow := (· ^ ·)
  lt := (· < ·)

variable {n : Nat}

theorem standardVal (e : Env n) (t : Term n) : val e t = t.eval e := by
  induction t with
  | var | num => rfl
  | add s t a b | mul s t a b | pow s t a b =>
    rw [val,Term.eval,a,b]
    rfl

theorem standardSat (e : Env n) (p : Form n) : sat e p ↔ p.eval e := by
  induction p with
  | eq x y => rw [sat,Form.eval,standardVal,standardVal]
  | lt x y =>
    rw [sat,Form.eval,standardVal,standardVal]
    exact Iff.rfl
  | neg p h =>
    rw [sat,Form.eval]
    exact not_congr (h e)
  | imp p q h k =>
    rw [sat,Form.eval]
    exact imp_congr (h e) (k e)
  | all p h =>
    rw [sat,Form.eval]
    exact forall_congr' fun x => h (ext x e)

scoped instance arithmeticPA : IsPA Nat where
  ax h e := (standardSat e _).mpr (h.sound e)

variable {M : Type} [Ops M] [IsPA M]

theorem valLift (e : Env n) (t : Term n) :
    (num (val e t) : M) = val (fun i => num (e i)) t := by
  rw [standardVal]
  induction t with
  | var | num => rfl
  | add s t a b => rw [Term.eval,val,num_add,a,b]
  | mul s t a b => rw [Term.eval,val,num_mul,a,b]
  | pow s t a b => rw [Term.eval,val,num_pow,a,b]

theorem closedLift (t : LaverReflection.T) :
    (num (closedCode (M := Nat) t) : M) = closedCode t := by
  have env : (fun i : Fin 0 => (num (Fin.elim0 i) : M)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  unfold closedCode
  rw [valLift,env]

theorem succLift (x : Nat) : (num (S x) : M) = S (num x) := numeral x
theorem plusLift (x y : Nat) : (num (add x y) : M) = add (num x) (num y) := num_add x y
theorem pairLift (x y : Nat) : (num (pair x y) : M) = pair (num x) (num y) := num_pair x y

theorem fieldsLift (xs : List Nat) :
    (num (xs.foldr pair (num 0)) : M) = (xs.map num).foldr pair (num 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr,pairLift,ih,List.map_cons,List.foldr]

theorem packLift (k : Nat) (xs : List Nat) :
    (num (H.pack k xs) : M) = H.pack k (xs.map num) := by
  rw [H.pack,pairLift,fieldsLift]
  rfl

theorem acLift : (num (ac : Nat) : M) = ac := closedLift _
theorem embLift : (num (embeddings : SchemeData Nat).body : M) =
    (embeddings : SchemeData M).body := closedLift _
theorem hugeLift : (num (measures : SchemeData Nat).body : M) =
    (measures : SchemeData M).body := closedLift _

theorem seedLift : (num (seedFormula : Nat) : M) = seedFormula := by
  simp only [seedFormula,succAt,iffS,orS,andS,allS,equal,member,negS,impS,
    packLift,List.map_cons,List.map_nil,embLift,hugeLift] <;> rfl

theorem collapseLift : (num (collapseFormula : Nat) : M) = collapseFormula := by
  simp only [collapseFormula,high,previous,succAt,iffS,orS,andS,exS,allS,equal,member,negS,impS,
    packLift,List.map_cons,List.map_nil,embLift,hugeLift] <;> rfl

#print axioms arithmeticPA
#print axioms collapseLift
end LTF.HUGE.Finite

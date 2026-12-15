import LTF.RULES.TrialDigitTask

/-! Minimality only picks a deterministic label. The test itself
uses the original arithmetic truth relation on the full tuple. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {A B : M → M → Prop} {i j k x y z u v n m a c d e t : M}

variable {R : M → M → M → M → Prop}

theorem tupleDef (dp : Definable₄ R) :
    Definable₄ (fun u v e a => Tuple (R u v) e a) := by
  unfold Definable₄ Tuple Gets
  repeat' first
    | apply app₄ dp
    | apply H.dp_drops
    | apply dp_ex
    | apply dp_all
    | apply dp_and
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem actDef : Definable₄ (Act (M := M)) := by
  unfold Definable₄ Act
  definable

theorem modeDef : Definable₄ (fun k c n a : M => Mode k c (pair n a)) := by
  unfold Definable₄ Mode
  repeat' first
    | apply app₂ SUPPLY.Output.holdsDef
    | apply dp_and
    | apply dp_or
    | apply dp_not
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem taskDef (dp : Definable₄ R) :
    Definable₄ (fun u v i n => Task (R u v) i n) := by
  unfold Definable₄ Task op seek
  repeat' first
    | apply app₄ (tupleDef dp)
    | apply app₄ modeDef
    | apply app₄ actDef
    | apply app₄ dp
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem leastDef (dp : Definable₄ R) :
    Definable₄ (fun u v i n => Least (R u v) i n) := by
  have td := taskDef dp
  unfold Definable₄ Least
  exact dp_and td (dp_all (dp_imp (dp_lt (dt_var 0) (dt_var 4))
    (dp_not (app₄ td (dt_var 1) (dt_var 2) (dt_var 3) (dt_var 0)))))

def requests (M : Type) [Ops M] [IsPA M] : Request M where
  ask := Least
  localAt := fun f t => t.map f
  one := fun a b => a.only b
  small := fun a => a.1.fit
  express := leastDef

theorem Task.choose (defA : Definable₂ A) (q : Task A i n) :
    ∃ m, Least A i m := by
  have dr : Definable₄ (fun (_ _ : M) x y => A x y) :=
    app₂ defA (dt_var 2) (dt_var 3)
  have d : Definable (Task A i) :=
    app₄ (taskDef dr) (dt_const i) (dt_const i) (dt_const i) (dt_var 0)
  obtain ⟨m,b,sm⟩ := H6.Names.least d n q
  exact ⟨m,b,sm⟩

#print axioms requests
#print axioms Task.choose
end LTF.RULES.LongTrial.Number

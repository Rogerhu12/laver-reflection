import LTF.A.Henkin
import LTF.A.SubInterpret
import LTF.A.SubTotal

/-!
# Producing codes of closed arithmetic instances

Free parameters, including nonstandard ones, are interpreted as numbers of
the model. Only the source syntax is fixed. The certificate includes the
depth of every judgment, incremented in quantified bodies.
-/
namespace LTF.A
open Laver.Arith (PA Form Term)
namespace Model
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem drops_pack (e : Fin n → M) : Drops (pack e) (num n) (num 0) := by
  induction n with
  | zero => exact drops_start _
  | succ n ih =>
    rw [numeral]
    exact drops_next (e 0) (ih (fun i => e i.succ))

theorem instantiate (e : Fin n → M) (p : Block n) :
    ∃ q, ∃ l, Drops (pack e) l (num 0) ∧ Formed (num p.code) l ∧
      ∃ d x y, num p.code = pair d x ∧ q = pair d y ∧ Inst.Cert (pack e) (num 2) x d y := by
  obtain ⟨y,h⟩ := Inst.bd_total (d:=p.arity) e p.body rfl
  exact ⟨pair (num p.arity) y,num n,drops_pack e,formed_num n p,
    num p.arity,num p.body.code,y,num_pair ..,rfl,h⟩

theorem valid_singleton (p : Block 1) :
    Valid (.all (.ex (Outer.instanceGraph (.num p.code) (Outer.single (.var 1)) (.var 0)))) := by
  intro N _ _
  rw [sat]
  intro k
  rw [sat_ex]
  obtain ⟨q,h⟩ := instantiate (ext k (Fin.elim0 : Fin 0 → N)) p
  exact ⟨q,(sat_instanceGraph ..).mpr h⟩

end Model

namespace Outer

theorem substitute_one (p : Block 1) :
    PA (.all (.ex (instanceGraph (.num p.code) (single (.var 1)) (.var 0)))) :=
  Model.completeness (Model.valid_singleton p)

/-- The same proof works at a symbolic input in the PA proof generator. -/
theorem substituteFixed :
    PA (.all (.ex (instanceGraph fixed (single (.var 1)) (.var 0)))) :=
  substitute_one sigmaBlock

end Outer
end LTF.A

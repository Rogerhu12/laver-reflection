import LTF.EXPORT.LogicalCertificates

namespace LTF.EXPORT.Logical
open Laver.Arith (Term Form)
open LTF.A.Model LTF.B.Recode
open LTF.B.Internal (nodeT)
variable {M : Type} [Ops M] {n : Nat}

def formedF : Form 1 :=
  .all (.imp (.lt (.var 1) (.var 0))
    (plug certificateF (nodeT 0 [.var 1,.var 0])))

def selfF : Form 1 :=
  .all (plug certificateF (nodeT 2 [.var 1,.var 0,.var 0,.var 1]))

def absentAt (a x : Term n) : Form n :=
  plug certificateF (nodeT 1 [a,x])

def replacedAt (a x y b : Term n) : Form n :=
  plug certificateF (nodeT 2 [a,x,y,b])

def namedAt (x a : Term n) : Form n :=
  .and (plug formedF a) (.and (plug selfF a)
    (.all (.imp (.neg (.eq (.var 0) x.lift)) (absentAt a.lift (.var 0)))))

theorem satFormed (a : M) : holds formedF a ↔ Formed a := by
  simp only [holds,formedF,sat,satPlug]
  change (∀ h, lt a h → holds certificateF (well a h)) ↔ Formed a
  simp only [satCertificate,Formed]

theorem satSelf (a : M) : holds selfF a ↔ Self a := by
  simp only [holds,selfF,sat,satPlug]
  change (∀ x, holds certificateF (replaceRow a x x a)) ↔ Self a
  simp only [satCertificate,Self,Replaced]

theorem satAbsentAt (ρ : Fin n → M) (a x : Term n) :
    sat ρ (absentAt a x) ↔ Absent (val ρ a) (val ρ x) := by
  simp only [absentAt,satPlug,satCertificate] <;> rfl

theorem satReplacedAt (ρ : Fin n → M) (a x y b : Term n) :
    sat ρ (replacedAt a x y b) ↔ Replaced (val ρ a) (val ρ x) (val ρ y) (val ρ b) := by
  simp only [replacedAt,satPlug,satCertificate] <;> rfl

theorem satNamedAt (ρ : Fin n → M) (x a : Term n) :
    sat ρ (namedAt x a) ↔ Named (val ρ x) (val ρ a) := by
  simp only [namedAt,sat_and,sat,satPlug,satFormed,satSelf,satAbsentAt,val_lift,val] <;> rfl

theorem formedDefinable : Definable (Formed (M := M)) := by
  have e : Formed (M := M) = holds formedF :=
    funext fun a => propext (satFormed a).symm
  rw [e]
  exact definableHolds _

theorem selfDefinable : Definable (Self (M := M)) := by
  have e : Self (M := M) = holds selfF :=
    funext fun a => propext (satSelf a).symm
  rw [e]
  exact definableHolds _

end LTF.EXPORT.Logical

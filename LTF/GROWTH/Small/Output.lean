import LTF.GROWTH.Small.Band

/-! A semantic input to the original pair checker. We invoke its
existing PA extraction proof, including all the eligibility tests. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open LTF.D.Internal (two)
variable {N : Nat}

def Apart (prev base t : M) (u v : Strip M) :=
  lt prev base ∧ lt base u.p ∧ lt u.cap v.p ∧ lt v.cap t

def Jump (H s c a : M) (u v : Strip M) :=
  lt a (P s) ∧ Free s c a u.p ∧ Act s c a u.p v.p ∧
    ∀ i, lt i H → Hits s c a u.code v.code i

def Input (H s c T t prev base a : M) (u v : Strip M) :=
  lt (num 5) H ∧ Apart prev base t u v ∧ u.valid H s c T ∧ v.valid H s c T ∧
    Jump H s c a u v ∧ Digit s T (num 0) t ∧ lt t s

omit [IsPA M] in
theorem satJump (ρ : Fin N → M) (w : D.Internal.Window N) :
    sat ρ w.jump ↔ Jump (val ρ w.H) (val ρ w.s) (val ρ w.M) (val ρ w.P)
      (stripAt ρ w.left) (stripAt ρ w.right) := by
  simp only [D.Internal.Window.jump,D.Internal.Window.moveBody,sat_and,sat_fixes,
    sat_action,sat_below,satHit,two,sat,val_lift,val,ext_zero] <;> rfl

omit [IsPA M] in
theorem satInput (ρ : Fin N → M) (w : D.Internal.Window N) :
    sat ρ w.input ↔ Input (val ρ w.H) (val ρ w.s) (val ρ w.M) (val ρ w.T)
      (val ρ w.t) (val ρ w.prev) (val ρ w.base) (val ρ w.P)
      (stripAt ρ w.left) (stripAt ρ w.right) := by
  simp only [D.Internal.Window.input,D.Internal.Window.separated,sat_and,satJump,satBand,
    sat_read,sat,val] <;> rfl

theorem output (ρ : Fin N → M) (w : D.Internal.Window N)
    (h : Input (val ρ w.H) (val ρ w.s) (val ρ w.M) (val ρ w.T)
      (val ρ w.t) (val ρ w.prev) (val ρ w.base) (val ρ w.P)
      (stripAt ρ w.left) (stripAt ρ w.right)) :
    sat ρ w.result := by
  have pf : Laver.Arith.Proof [] (.imp w.input w.result) := .intro (w.extract (.here _ _))
  have q : sat ρ w.input → sat ρ w.result := sound pf ρ
  exact q ((satInput ..).mpr h)

#print axioms output
end LTF.GROWTH.Small

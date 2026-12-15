import LTF.CHOICE.TapeStepJump

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

namespace Step
variable (T : Step B F δ k m)
include T

theorem jumpAfter (h : Carries r s k P Q) (C : P.Context H) (D : Q.Context K)
    (same : h.pre K = H) (l : r P.base (B.stage δ)) (g : r P.graph (B.stage δ))
    (rich : Lift.Rich D.mem) {a U L : C.Universe} {R : LTF.CHOICE.Poset C.mem}
    (md : C.mem a (C.check B δ)) (reg : Regular C.mem a) (dc : BelowDC C.mem a)
    (keys : Product C.mem a (C.check B δ) U)
    (v : ColumnValues (C.base B) a (C.check B δ) L) (p : Presents C.mem a U L R)
    (q : R.Cond) :
    ∃ J, ∃ E : R.Context J, J q ∧ Regular E.mem (E.check (C.base B) (C.check B δ)) ∧
      BelowDC E.mem (E.check (C.base B) (C.check B δ)) := by
  obtain ⟨j,n,u,_⟩ := T.lowerLift h C D same l g
  exact u.jump rich md reg dc keys v p q

theorem jumpThrough (C : P.Context H) (l : r P.base (B.stage δ)) (g : r P.graph (B.stage δ))
    (rich : ∀ (Q : LTF.CHOICE.Poset s) (h : Carries r s k P Q) (D : Q.Context (h.post H)), Lift.Rich D.mem)
    {a U L : C.Universe} {R : LTF.CHOICE.Poset C.mem}
    (md : C.mem a (C.check B δ)) (reg : Regular C.mem a) (dc : BelowDC C.mem a)
    (keys : Product C.mem a (C.check B δ) U)
    (v : ColumnValues (C.base B) a (C.check B δ) L) (p : Presents C.mem a U L R)
    (q : R.Cond) :
    ∃ J, ∃ E : R.Context J, J q ∧ Regular E.mem (E.check (C.base B) (C.check B δ)) ∧
      BelowDC E.mem (E.check (C.base B) (C.check B δ)) := by
  let Q := oldOrder T.initial P
  have h : Carries r s k P Q := ⟨T.initial,rfl,rfl⟩
  have D := T.higherContext h C
  exact T.jumpAfter h C D (h.prePost H) l g (rich Q h D) md reg dc keys v p q

#print axioms jumpAfter
#print axioms jumpThrough
end Step
end LTF.CHOICE.Collapse

import LTF.CHOICE.QuotientCode
import LTF.CHOICE.LiftForce

namespace LTF.CHOICE
open A.Model G DESCENT

theorem Indexed.rich {M X : Type} [Ops M] [IsPA M] (N : Indexed M X) :
    Lift.Rich N.mem := by
  intro P p
  obtain ⟨H,g,m,_⟩ := N.through P p
  exact ⟨H,g,m⟩

theorem richThrough {M X : Type} [Ops M] [IsPA M] (w : World M X)
    (B : Base w.mem) (P : Poset w.mem) (p : P.Cond) :
    ∃ (H : P.Cond → Prop) (C : P.Context H), H p ∧ Lift.Rich C.mem := by
  obtain ⟨H,g,t,d⟩ := GroundCode.through w P p
  have C : P.Context H := ⟨B.rows,B.sep,g⟩
  have h := Lift.traceDef p d
  let N : Indexed M C.Universe := ⟨C.names h,C.mem,C.quotientEdge h⟩
  exact ⟨H,C,t,N.rich⟩

#print axioms richThrough
end LTF.CHOICE

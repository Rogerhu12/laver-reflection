import LTF.CHOICE.Scope
import LTF.CHOICE.Interval
import LTF.CHOICE.TapeCoherentStep

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M} (O : Orbit w k d)

def Reflects (p : B.Fm) (a : X) :=
  ∀ A, O.D.base.stage a = A → ∀ U, Reads w.mem O.f A U → Coherent w.mem p A U

theorem reflectsPure (p : B.Fm) : TypedPure w.mem id (O.Reflects p) := by
  unfold Reflects
  apply TypedPure.all
  apply TypedPure.imp (O.D.base.stageDef (.wk .root) .top)
  apply TypedPure.all
  exact .imp (TypedPure.reads (.param O.f) (.wk .top) .top)
    (Coherent.pure w.mem p (.wk .top) .top)

theorem adjacentAux (p : B.Fm) (base : O.Reflects p O.start.val)
    (h : lt i d) : Coherent w.mem p (O.stage i) (O.stage (S i)) := by
  have step (n : M) (l : lt n d) (t : O.Reflects p (O.point n)) :
      O.Reflects p (O.point (S n)) := by
    rintro A rfl U m
    have g := O.stageMoved l
    exact O.E.stepCoherent (O.low (le_of_lt l)) (O.low (succ_le_of_lt l))
      g m p (t _ rfl _ g)
  exact O.induct (O.reflectsPure p) base step (le_of_lt h) _ rfl _ (O.stageMoved h)

theorem between (p : B.Fm) (base : O.Reflects p O.start.val)
    (l : le i j) (h : le j d) : Coherent w.mem p (O.stage i) (O.stage j) := by
  let Q := fun x => ∀ U, O.D.base.stage x = U → Coherent w.mem p (O.stage i) U
  have q : TypedPure w.mem id Q := by
    unfold Q
    apply TypedPure.all
    exact .imp (O.D.base.stageDef (.wk .root) .top)
      (Coherent.pure w.mem p (.param _) .top)
  have b : Q (O.point i) := by
    rintro U rfl θ η a
    have e : θ = η := funext fun k => Subtype.ext (a k)
    rw [e]
    exact Iff.rfl
  have step (n : M) (in' : le i n) (nd : lt n d) (a : Q (O.point n)) :
      Q (O.point (S n)) := by
    rintro U rfl θ η pairs
    let z : Nat → Obj w.mem (O.stage n) :=
      fun m => ⟨(θ m).val,O.nested in' (le_of_lt nd) _ (θ m).property⟩
    exact (a _ rfl θ z (fun _ => rfl)).trans (O.adjacentAux p base nd z η pairs)
  exact O.interval q b step l h _ rfl

#print axioms between
end LTF.CHOICE.Orbit

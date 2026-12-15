import LTF.CHOICE.TapeTerminalResult
import LTF.CHOICE.TapeOrbitUpper
import LTF.CHOICE.TapeMaster

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT Lift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {m : M} (O : Orbit w k (topIndex m)) {s : O.Layer (topIndex m)}

abbrev summit : O.Layer (topIndex m) :=
  O.levelIn (lt_succ_self (S (S (S m)))) (le_refl _)

theorem construct (U : Syntax.Build (O.rel (topIndex m)) s O.summit)
    (B : Base (O.rel (topIndex m))) (v : U.Valid B)
    (a b : Sites (O.rel (topIndex m)) U.D.tail)
    (ea : a.val.val = O.point (S m)) (eb : b.val.val = O.point (S (S m)))
    (l : O.rel (topIndex m) a.val b.val)
    (da : O.rel (topIndex m) a.val U.D.direct) (db : O.rel (topIndex m) b.val U.D.direct)
    (dt : O.rel (topIndex m) O.summit U.D.direct)
    (small : O.rel (topIndex m) (U.F.side a).graph (B.stage O.summit))
    (baseMoved : Reads w.mem O.f (U.F.side a).base.val (U.F.side b).base.val)
    (orderMoved : Reads w.mem O.f (U.F.side a).graph.val (U.F.side b).graph.val)
    (image : (U.F.side a).Cond → (U.F.side b).Cond)
    (act : ∀ p : (U.F.side a).Cond, Reads w.mem O.f p.val.val (image p).val.val)
    (master : ∃ q, Lift.Aligned (U.F.between U.limits (a := a) (b := b) l) image q) :
    Realized (O.model (le_refl _)) m := by
  have top := le_refl (topIndex m)
  let W := O.model top
  obtain ⟨G,J,tr,inc⟩ := U.totalGeneric (w := W) (a := a) (b := b) B l image master
  have first := Syntax.Build.atStage (U := U) (B := B) (J := J) a ((v.rounds da J).stabilizes)
  have second := Syntax.Build.atStage (U := U) (B := B) (J := J) b ((v.rounds db J).stabilizes)
  have h := lt_succ_self (S (S m))
  have ub := lt_trans h (lt_succ_self _)
  have ua := lt_trans (lt_succ_self (S m)) ub
  have qa : a.val = O.levelIn ua top := Subtype.ext ea
  have qb : b.val = O.levelIn ub top := Subtype.ext eb
  rw [qa] at first
  rw [qb] at second
  have inf := O.layerInf top
  let u := numerals (w := W) B inf
  have above := O.upper (d := S (S (S m))) (U.F.atContext U.limits B J a)
    (U.F.atContext U.limits B J b) J B h (v.small dt a (U.site a)) small
    baseMoved orderMoved (fun p hp => ⟨image p,inc p hp,act p⟩) first second u
  exact Syntax.Build.Valid.finish (w := W) (U := U) v dt J tr inf
    (O.levelOmega top) (O.large (le_of_lt (lt_succ_self (S (S (S m)))))) u above

#print axioms construct
end LTF.CHOICE.Orbit

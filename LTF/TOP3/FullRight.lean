import LTF.TOP3.FullRoom
import LTF.TOP3.ImageLogic

/-! The existential-to-member direction of the displayed
replacement biconditional. The precondition remains at the
original assignment until a particular challenge is given. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem fullRight (ok : WF a) (small : lt (output a) d) (low : lt (precondition a) d)
    (bound : lt (arrow (existsC (num 0) (localBody a))
      (Names.holds (num 1) (output a))) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi (lowMatrix low).1 a₀ y)
    (total : (verdict c g p v hi (precondition a)).pos w)
    (orig : trackName w rep.1 (output a) (num 1) u)
    (step : Point.Step (num 25) u o) :
    (verdict c g p v hi (arrow (existsC (num 0) (localBody a))
      (Names.holds (num 1) (output a)))).pos o := by
  let D := trackName w rep.1 (output a) (num 1)
  let f := verdict c g p v hi
  let N := (f (Names.holds (num 1) (output a))).neg
  let A := project (num 0) (D.both N)
  have deny : Closes (num 19)
      ((A.both (f (Names.holds (num 0) (input a))).pos).both (f a).pos) := by
    rintro o v' path ⟨⟨⟨u,alt,⟨j,track⟩,no⟩,hit⟩,yes⟩
    obtain ⟨z,z₁⟩ := Env.Good.get u.valid (Names.lhs (j := 1) _ (argR bound))
    have neg := (fullMem (w := u) tbl hi (argR bound) z₁ track.value).2.mp no
    exact fullFailure tbl logic ok small low source rep total track
      (Unique.reverse alt) z₁ hit yes neg path
  have stop : Closes (num 24) ((D.both N).both (f (existsC (num 0) (localBody a))).pos) := by
    rw [numeral 23,numeral 22,numeral 21,numeral 20,numeral 19]
    apply logic.denySome (A := A) (argL bound)
    · intro u z q e
      exact ⟨u,Unique.reverse e,q⟩
    intro u z step bad
    exact logic.rejectConjunction (exLow (argL bound)).2 deny step bad
  rw [numeral 24] at step
  apply (logic.imp bound).abstracted (P := D) _ step orig
  intro u z r t
  exact stop r ⟨⟨t.1,t.2.2⟩,t.2.1⟩

#print axioms fullRight
end LTF.TOP3.Command.Heredity.Expiry
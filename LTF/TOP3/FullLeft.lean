import LTF.TOP3.FullRight

/-! A stored image member yields a positive existential. The two
directions of the biconditional refer to the same installed name. -/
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

theorem fullLeft (ok : WF a) (small : lt (output a) d) (low : lt (precondition a) d)
    (bound : lt (arrow (Names.holds (num 1) (output a))
      (existsC (num 0) (localBody a))) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi (lowMatrix low).1 a₀ y)
    (orig : trackName w rep.1 (output a) (num 1) u)
    (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (arrow (Names.holds (num 1) (output a))
      (existsC (num 0) (localBody a)))).pos o := by
  rw [numeral 4] at step
  apply (logic.imp bound).abstracted (P := trackName w rep.1 (output a) (num 1)) _ step orig
  rintro u v' path ⟨⟨j,track⟩,edge,no⟩
  have l := exLow (argR bound)
  obtain ⟨z,z₁⟩ := Env.Good.get u.valid (Names.lhs (j := 1) _ (argL bound))
  have mem := (fullMem (w := u) tbl hi (argL bound) z₁ track.value).1.mp edge
  obtain ⟨f,alt,hit,yes⟩ := fullDecode tbl (lowMatrix low).1 ok small source rep track
    z₁ l.1 (argL (subLow low)) mem
  apply (verdict c g p v hi _).reject.clash _ ((verdict c g p v hi _).neg.stable path no)
  apply logic.exLater (k := 2) (argR bound) path alt
  intro z e
  exact logic.andYes l.2 e hit yes

theorem fullIffAt (ok : WF a) (small : lt (output a) d) (low : lt (precondition a) d)
    (bound : lt (imageClause a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi (lowMatrix low).1 a₀ y)
    (total : (verdict c g p v hi (precondition a)).pos w)
    (orig : trackName w rep.1 (output a) (num 1) u)
    (step : Point.Step (num 27) u o) :
    (verdict c g p v hi (imageClause a)).pos o := by
  change (Point.frame c.series (Env.slots (finite g p) d)).Step (num 27) u o at step
  obtain ⟨v',h₁,h₂⟩ := Frame.parts (i := 25) (j := 2) step
  apply logic.andYes bound h₂
  · obtain ⟨r,e,k⟩ := Frame.parts (i := 5) (j := 20) h₁
    exact (verdict c g p v hi _).pos.stable k
      (fullLeft tbl logic ok small low (conjLow bound).1 source rep orig e)
  exact fullRight tbl logic ok small low (conjLow bound).2 source rep total orig h₁

#print axioms fullIffAt
end LTF.TOP3.Command.Heredity.Expiry
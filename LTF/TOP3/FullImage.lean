import LTF.TOP3.FullLeft

/-! Choose a single image at the successor column before the
universally queried member is known. -/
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

theorem fullForall (ok : WF a) (small : lt (output a) d)
    (low : lt (precondition a) d) (bound : lt (quant (num 1) (imageClause a)) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi (lowMatrix low).1 a₀ y)
    (total : (verdict c g p v hi (precondition a)).pos w)
    (orig : trackName w rep.1 (output a) (output a) u)
    (step : Point.Step (num 28) u o) :
    (verdict c g p v hi (quant (num 1) (imageClause a))).pos o := by
  apply logic.allYes (D := trackName w rep.1 (output a) (output a))
    (k := 27) bound step orig
  rintro r z v' time ⟨j,t⟩ alt
  exact fullIffAt tbl logic ok small low (subLow bound) source rep total
    ⟨j,t.atArg (outputNe a) alt rfl⟩ time

theorem fullImage (mark : le (num 2) d)
    (ok : WF a) (low : lt (precondition a) d)
    (bound : lt (existsC (output a) (quant (num 1) (imageClause a))) d)
    (source : Env.At d b w.arg (input a) a₀)
    (total : (verdict c g p v hi (precondition a)).pos w)
    (step : Point.Step (num 31) w o) :
    (verdict c g p v hi (existsC (output a) (quant (num 1) (imageClause a)))).pos o := by
  change (Point.frame c.series (Env.slots (finite g p) d)).Step (num 31) w o at step
  obtain ⟨u,time,rest⟩ := Frame.parts (i := 1) (j := 30) step
  have h := Point.forward time zero_lt_one
  have endAt := lt_of_le_of_lt (succ_le_of_lt h.sep) (h.dst.bound (zero_le _))
  obtain ⟨y,rep⟩ := tapeImage (C := c) g w (Env.Good.ok w.valid source) endAt tbl hi mark a
    (lowMatrix low).1
  obtain ⟨z,alt,orig⟩ := enter w rep.1 time (output a) (exLow bound).1
  apply logic.exLater (k := 28) bound rest alt
  intro v' t
  exact fullForall tbl logic ok (exLow bound).1 low (exLow bound).2 source rep total orig t

theorem fullReplacement (mark : le (num 2) d)
    (ok : WF a) (low : lt (replacement a) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 33) (replacement a) := by
  apply logic.validAll (k := 32) low
  apply validAt
  intro w o path
  rw [numeral 31] at path
  apply (logic.imp (subLow low)).abstracted (P := Test.top _) _ path trivial
  rintro z v' step ⟨_,total,no⟩
  obtain ⟨a₀,source⟩ := Env.Good.get z.valid (varLow low)
  have yes := fullImage tbl logic mark ok (argL (subLow low)) (argR (subLow low))
    source total step
  exact (verdict c g p v hi _).reject.clash yes ((verdict c g p v hi _).neg.stable step no)

#print axioms fullReplacement
end LTF.TOP3.Command.Heredity.Expiry
import LTF.TOP2.LanguagePowerInstall

/-!
# The power comparison on the graded table

Choose the set of admissible names before the proposed subset.
A counterexample to the next universal test supplies one candidate,
and one compression leaves fourteen steps for its positive answer.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


open LTF.B (Fm)

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem refute (f : Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (rep : Shelter.Prepared w y) (tr : Following w y (num 5) (num 2) u j)
    (src : Env.At d b w.arg (num 4) a) (oz : Env.At d b u.arg (num 2) z)
    (lo : lt (proposal r) d)
    (path : Point.Step (num 15) u o)
    (no : (verdict c g p v hi (proposal r)).neg u) : False := by
  have h := (exLow lo).2
  have l := conjLow h
  have room := tall hi l.2
  have short := lt_trans (lt_succ_self _) room
  have beyond := tr.later path
  obtain ⟨q,m,ret⟩ := Relative.returning beyond.row beyond.edge room
  have span : Point.Step (S (num 14)) u o := by rw [← numeral]; exact path
  obtain ⟨v',first,last⟩ := Point.splitEnd span
  obtain ⟨u',o',mov,remain,same,arg⟩ := Point.compress span first last short ret.row ret.low
  obtain ⟨z',edit,hit,known⟩ := install (u' := u') tbl hi rep tr src oz path ret room short
    same arg (exLow lo).1 l.1
  let A := verdict c g p v hi (proposal r)
  apply A.reject.clash _ (A.neg.stable remain (A.neg.cov mov no))
  apply logic.exLater (k := 12) lo remain edit
  intro n step
  obtain ⟨b',early,late⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 10) (j := 2) step
  exact logic.andYes h late
    ((verdict c g p v hi _).pos.stable early hit)
    (probesAt tbl logic f code free l.2 short known early)

theorem allProposals (f : Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (rep : Shelter.Prepared w y) (known : trackName w rep.1 (num 5) (num 5) u)
    (src : Env.At d b w.arg (num 4) a)
    (lo : lt (quant (num 2) (proposal r)) d) (path : Point.Step (num 16) u o) :
    (verdict c g p v hi (quant (num 2) (proposal r))).pos o := by
  obtain ⟨K,law⟩ := logic.all lo
  rw [numeral 15] at path
  apply law.rejects.abstracted (P := trackName w rep.1 (num 5) (num 5)) _ path known
  rintro m n step ⟨⟨j,t⟩,bad⟩
  obtain ⟨u',alt,_,no⟩ := (law.read trivial).mp bad
  obtain ⟨o',time,_⟩ := (logic.change (varLow lo)).lift step trivial alt
  obtain ⟨z,oz⟩ := Env.Good.get u'.valid (varLow lo)
  exact refute tbl logic f code free rep (t.atArg (ne (by decide)) alt rfl)
    src oz (subLow lo) time no

theorem opened (f : Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (lo : lt (command r) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 20) (command r) := by
  have h := subLow lo
  have two : le (num 2) H := le_of_lt (lt_trans
    (num_lt.mpr (by decide : 2 < 4)) (lt_trans (varLow lo) hi))
  apply logic.validAll (k := 19) lo
  apply validAt
  intro w o path
  obtain ⟨m,first,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 1) (j := 18) path
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (m.front.bound (zero_le _))
  obtain ⟨a,src⟩ := Env.Good.get w.valid (varLow lo)
  obtain ⟨y,rep⟩ := Shelter.prepare w two small
  obtain ⟨u,alt,orig⟩ := enter w rep.1 first (num 5) (exLow h).1
  apply logic.exLater (k := 16) h last alt
  intro z step
  exact allProposals tbl logic f code free rep orig src (exLow h).2 step

end
#print axioms refute
#print axioms allProposals
#print axioms opened
end LTF.TOP3.Command.Heredity.Expiry.Power

import LTF.TOP2.LanguageGatherInstall

/-!
# A collection command on the graded table

The five steps in the inner test pay for one compression,
two steps of conjunction and two of existential introduction.
The output name is chosen before both challenges. No value
of the possible output is required in the original domain.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


noncomputable def clause (r : M) :=
  arrow (holds (num 0) (input r)) (arrow r (answer (output r) r))

noncomputable def code (r : M) :=
  quant (input r) (existsC (output r) (quant (num 0) (quant (num 1) (clause r))))

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem impossible (rep : Shelter.Prepared w y) (tr : Track w y (output r) u j)
    (src : Env.At d b w.arg (input r) a)
    (ok : WF r) (low : lt (clause r) d) (small : lt (output r) d)
    (path : Point.Step (num 5) u o)
    (edge : (verdict c g p v hi (holds (num 0) (input r))).pos u)
    (yes : (verdict c g p v hi r).pos u)
    (no : (verdict c g p v hi (answer (output r) r)).neg u) : False := by
  have tall : lt (S (depth r)) H := by
    have z := lt_of_le_of_lt (succ_le_of_lt (Height.left r (answer (output r) r))) (argR low)
    exact lt_of_le_of_lt (succ_le_of_lt (lt_of_le_of_lt (depthLow r) z)) hi
  have wide : le (Run.width r) (output r) :=
    le_trans (le_add_right (Run.width r) (num 2)) (le_add_right (input r) (num 1))
  have atEnd := tr.later path
  have here := atEnd.kept _ (indices r).first (indices r).second (inputNe r) _ src
  obtain ⟨x,atX⟩ := Env.Good.get o.valid (Names.lhs (j := 1) _ (argL low))
  have mem := (fullMem (w := o) tbl hi (argL low) atX here).1.mp
    ((verdict c g p v hi _).pos.stable path edge)
  have test := (verdict c g p v hi r).pos.stable path yes
  obtain ⟨q,m,ret⟩ := Relative.returning atEnd.row atEnd.edge tall
  rw [numeral 4] at path
  obtain ⟨v',start,last⟩ := Point.splitEnd path
  obtain ⟨u',o',mov,remain,same,arg⟩ := Point.compress path start last
    (lt_trans (lt_succ_self _) tall) ret.row ret.low
  have l := argR (argR low)
  obtain ⟨z,edit,member,hit⟩ := install (o := u') tbl hi rep atEnd ret
    (le_of_lt (lt_succ_self _)) (le_of_lt tall) (Env.Good.ok w.valid src) atX mem
    same arg ok wide small l (outputNe r) test
  let A := verdict c g p v hi (answer (output r) r)
  apply A.reject.clash _ (A.neg.stable remain (A.neg.cov mov no))
  apply logic.exLater (k := 2) l remain edit
  intro z' step
  exact logic.andYes (exLow l).2 step member hit

theorem atClause (rep : Shelter.Prepared w y) (known : watch w rep (output r) u)
    (src : Env.At d b w.arg (input r) a)
    (ok : WF r) (low : lt (clause r) d) (small : lt (output r) d)
    (path : Point.Step (num 7) u o) :
    (verdict c g p v hi (clause r)).pos o := by
  let D := watch w rep (output r)
  let A := verdict c g p v hi (holds (num 0) (input r))
  let B := verdict c g p v hi (arrow r (answer (output r) r))
  rw [numeral 6] at path
  apply (logic.imp low).abstracted (P := D) _ path known
  rintro u' o' step ⟨tr,edge,no⟩
  apply B.reject.clash _ (B.neg.stable step no)
  rw [numeral 5] at step
  apply (logic.imp (argR low)).abstracted (P := D.both A.pos) _ step ⟨tr,edge⟩
  rintro u'' o'' time ⟨⟨⟨j,t⟩,source⟩,yes,bad⟩
  exact impossible tbl logic rep t src ok low small time source yes bad

theorem opened (ok : WF r) (lo : lt (code r) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 13) (code r) := by
  have h := subLow lo
  have two : le (num 2) H := le_trans (show le (num 2) (input r) from le_add_left ..)
    (le_of_lt (lt_trans (varLow lo) hi))
  apply logic.validAll (k := 12) lo
  apply validAt
  intro w o path
  obtain ⟨m,first,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 1) (j := 11) path
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (m.front.bound (zero_le _))
  obtain ⟨a,src⟩ := Env.Good.get w.valid (varLow lo)
  obtain ⟨y,rep⟩ := Shelter.prepare w two small
  obtain ⟨u,edit,orig⟩ := enter w rep.1 first (output r) (exLow h).1
  apply logic.exLater (k := 9) h last edit
  intro z step
  have l := (exLow h).2
  apply logic.allYes (k := 8) (D := trackName w rep.1 (output r) (output r)) l step orig
  rintro w' u' o' time ⟨j,t⟩ alt
  apply logic.allYes (k := 7) (D := trackName w rep.1 (output r) (num 0))
    (subLow l) time ⟨j,t.atArg (indices r).third alt rfl⟩
  rintro w'' u'' o'' later ⟨q,t'⟩ change
  exact atClause tbl logic rep ⟨q,start t' (outputNe r) change⟩ src ok
    (subLow (subLow l)) (exLow h).1 later

end
#print axioms impossible
#print axioms opened
end LTF.TOP3.Command.Heredity.Expiry.Gather

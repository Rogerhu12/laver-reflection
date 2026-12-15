import LTF.TOP3.FullFilter

/-! Positive separation in the table with equivalent representatives.
The test and all parameter reads use the same binary alphabet. -/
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


variable (tbl : Certified c g p v d) (logic : Legal c g p v hi) (mark : le (num 2) d)
include tbl logic mark

theorem chosenIff (ok : WF a) (small : lt (output a) d)
    (low : lt (condition (num 0) (input a) (output a) a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (test : SelectedAt w v hi (conjLow (iffLow low).2).2 a₀ y)
    (orig : trackName w test.1 (output a) (num 0) u)
    (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (condition (num 0) (input a) (output a) a)).pos o := by
  have l := iffLow low
  have r := (conjLow l.2).1
  have h := (conjLow l.2).2
  have arg : lt (num 0 : M) d := Names.lhs (j := 1) (output a) l.1
  apply logic.separateAt (D := trackName w test.1 (output a) (num 0)) low _ _ orig step
  · rintro u ⟨j,t⟩ m
    obtain ⟨x,f⟩ := Env.Good.get u.valid arg
    have hit := (fullMem (w := u) tbl hi l.1 f t.value).1.mp m
    obtain ⟨mem,yes⟩ := fullFilter tbl ok h small source test t f hit
    exact ⟨(fullMem (w := u) tbl hi r f
      (t.kept _ (indices a).first (indices a).second _ source)).1.mpr mem,yes⟩
  rintro u ⟨j,t⟩ m yes no
  obtain ⟨x,f⟩ := Env.Good.get u.valid arg
  have mem := (fullMem (w := u) tbl hi r f
    (t.kept _ (indices a).first (indices a).second _ source)).1.mp m
  exact fullFilterBack tbl mark ok h small source test t f mem yes
    ((fullMem (w := u) tbl hi l.1 f t.value).2.mp no)

theorem fullSeparation (ok : WF a) (low : lt (request a) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 10) (request a) := by
  apply logic.validAll (k := 9) low
  apply validAt
  intro w z path
  obtain ⟨u,e,last⟩ := Frame.parts (i := 1) (j := 8) path
  have q := subLow low
  have l := exLow q
  obtain ⟨a₀,source⟩ := Env.Good.get w.valid (varLow low)
  have hc := (conjLow (iffLow (subLow l.2)).2).2
  have r := Point.forward e zero_lt_one
  have sm := lt_of_le_of_lt (succ_le_of_lt r.sep) (r.dst.bound (zero_le _))
  obtain ⟨y,t⟩ := fullChoose (w := w) tbl hi mark hc sm (Env.Good.ok w.valid source)
  obtain ⟨o,alt,m⟩ := enter w t.1 e (output a) l.1
  apply logic.exLater (k := 6) q last alt
  intro v' step
  apply logic.allYes (D := trackName w t.1 (output a) (output a)) (k := 5) l.2 step m
  rintro u z v time ⟨j,b⟩ change
  exact chosenIff tbl logic mark ok l.1 (subLow l.2) source t
    ⟨j,b.atArg (indices a).third change rfl⟩ time

#print axioms fullSeparation
end LTF.TOP3.Command.Heredity.Expiry
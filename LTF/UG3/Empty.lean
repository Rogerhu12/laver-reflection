import LTF.UG3.EmptyClause

/-! A two-slot internal formula suffices for reflection of nonemptiness.
The untouched slot contains the alleged empty object, and it is the
membership formula on the two slots whose existential is reflected. -/
namespace LTF.UG3.Empty
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open AtomicClause
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def sourceTuple := conj (maps 10 6 3) (Coordinate.name 10 31 31)
private def matched := conj comparison WitnessTransfer.allFormulas
private def points := conj (maps 5 3 4) (conj (mem 31 3)
  (conj (query 5 31 41) (conj (vacuous 31) (conj (mem 42 4) (mem 41 4)))))
private def goal := neg (mem 42 41)

private def compare : Rule points (imp tag (imp sourceTuple
    (imp targetTuple (imp view (imp matched goal))))) := by
  let Γ := [mem 42 41,matched,view,targetTuple,sourceTuple,tag,points]
  have a : Seq Γ matched := Seq.top.weak
  have h : Seq Γ view := Seq.top.weak.weak
  have b : Seq Γ targetTuple := Seq.top.weak.weak.weak
  have s : Seq Γ sourceTuple := Seq.top.weak.weak.weak.weak
  have i : Seq Γ tag := Seq.top.weak.weak.weak.weak.weak
  have p : Seq Γ points := Seq.top.weak.weak.weak.weak.weak.weak
  have c := (((Seq.mp.liftTree Coordinate.coordinate).mp s.first.first.second).mp
    p.first.first.second).mp a.first.second.first
  have r : Seq Γ (imp (conj (mem 21 6) (conj (mem 31 3)
      (conj (query 10 21 31) (query 5 31 41)))) (query 11 21 41)) :=
    ((c.inst 21 (by decide)).inst 31 (by decide)).inst 41 (by decide)
  have t := r.mp (Seq.pair i.first.second.first (Seq.pair p.second.first
    (Seq.pair s.second.second p.second.second.first)))
  have g := h.first.spec.spec.spec.mp (Seq.pair i.first.first (Seq.pair i.first.second.first
    (Seq.intro i.second.weak)))
  have f : Seq Γ (imp (conj (mem 20 6) (mem 22 7)) (iff (witness 10 3 8) (witness 11 4 9))) :=
    (a.second.inst 20 (by decide)).inst 22 (by decide)
  have x := ((((((Seq.mp.liftTree positive).mp i).mp h.second.second.first).mp
    a.first.first).mp t).mp Seq.top).mp b
  have y := (((((Seq.mp.liftTree negative).mp i).mp h.second.first).mp s.second.second).mp
    p.second.second.second.first)
  have z := Seq.deny ((f.mp (Seq.pair i.first.first g)).second.mp x) y
  exact z.intro.intro.intro.intro.intro.intro.proof

private def localTest : Rule points (imp tag (imp sourceTuple (imp targetTuple (imp view goal)))) := by
  let Γ := [view,targetTuple,sourceTuple,tag,points]
  have h : Seq Γ view := Seq.top
  have s : Seq Γ sourceTuple := Seq.top.weak.weak
  have a := h.second.second.second.spec.mp s.first
  have z : Seq Γ (imp matched goal) :=
    (((((Seq.mp.liftTree compare).mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak.weak).mp
      s).mp Seq.top.weak).mp h
  have w := Seq.obtainEx a (z.weak.mp Seq.top) (fresh (by decide +kernel)) (by decide)
  exact w.intro.intro.intro.intro.intro.proof

private def sourceExists : Rule MemberTest.two (imp (mem 31 3) (ex 10 sourceTuple)) := by
  let Γ := [mem 31 3,MemberTest.two]
  have h : Seq Γ (imp MemberTest.two (imp (conj (mem 31 3) (mem 31 3))
      (ex 27 (conj (maps 27 6 3) (Coordinate.name 27 31 31))))) :=
    (((Seq.mp.liftTree (.generalize 23 (.generalize 33 (.generalize 32 Tuple.construct)))).inst 6
      (by decide)).inst 3 (by decide)).inst 31 (by decide)
  have v : Seq Γ (ex 10 sourceTuple) :=
    Alpha.convert ((h.mp Seq.top.weak).mp (Seq.pair Seq.top Seq.top)) (by decide)
  exact v.intro.intro.proof

private def targetExists : Rule MemberTest.two (imp (conj (mem 42 4) (mem 41 4))
    (ex 40 targetTuple)) := by
  let Γ := [conj (mem 42 4) (mem 41 4),MemberTest.two]
  have h : Seq Γ (imp MemberTest.two (imp (conj (mem 42 4) (mem 41 4))
      (ex 27 (conj (maps 27 6 4) (Coordinate.name 27 42 41))))) :=
    ((((Seq.mp.liftTree (.generalize 23 (.generalize 33 (.generalize 31
      (.generalize 32 Tuple.construct))))).inst 6 (by decide)).inst 4 (by decide)).inst 42
      (by decide)).inst 41 (by decide)
  have v : Seq Γ (ex 40 targetTuple) :=
    Alpha.convert ((h.mp Seq.top.weak).mp Seq.top) (by decide)
  exact v.intro.intro.proof

private def forCode : Rule points (imp tag (imp WitnessTransfer.matrix goal)) := by
  let Γ := [WitnessTransfer.matrix,tag,points]
  have i : Seq Γ tag := Seq.top.weak
  have p : Seq Γ points := Seq.top.weak.weak
  have h : Seq Γ view := (Seq.mp.liftTree inspect).mp Seq.top
  have a := ((Seq.mp.liftTree sourceExists).mp i.first).mp p.second.first
  have b := ((Seq.mp.liftTree targetExists).mp i.first).mp p.second.second.second.second
  have u := ((Seq.mp.liftTree localTest).mp p).mp i
  have z : Seq Γ goal := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide)
    exact ((u.weak.weak.mp Seq.top.weak).mp Seq.top).mp h.weak.weak
  exact z.intro.intro.intro.proof

private def reflectMember : Rule WitnessTransfer.allLengths (imp points goal) := by
  let Γ := [MemberTest.record,points,WitnessTransfer.allLengths]
  have t : Seq Γ MemberTest.record := Seq.top
  have p : Seq Γ points := Seq.top.weak
  have h : Seq Γ WitnessTransfer.allLengths := Seq.top.weak.weak
  have n : Seq Γ num := (Seq.mp.liftTree (Alpha.sound 56
    (Statement.inductiveAtZero.change 0 6) num (by decide))).mp t.first
  have d := ((Seq.mp.liftTree forCode).mp p).mp t.second
  have v : Seq Γ goal := (Height.unpack [7,8,9] (d.weak.mp Seq.top) (by decide +kernel)).intro.mp
    (h.spec.mp n)
  have k : Seq [] (ex 20 (ex 21 (ex 6 (ex 22 MemberTest.record)))) :=
    Alpha.convert (Seq.mp.liftTree SlotPair.construct) (by decide)
  have l := Height.unpack [20,21,6,22] v (by decide +kernel)
  exact (l.intro.mp k.weak.weak).intro.intro.proof

def transport (j d r : Nat) := imp (Endpoint.trans r) (all 31 (all 41
  (imp (mem 31 d) (imp (query j 31 41) (imp (vacuous 31) (vacuous 41))))))

def reflectEmpty : Rule OpenB.elementary (transport 5 3 4) := by
  let Γ := [vacuous 31,query 5 31 41,mem 31 3,Endpoint.trans 4,OpenB.elementary]
  have u : Seq Γ (vacuous 31) := Seq.top
  have q : Seq Γ (query 5 31 41) := Seq.top.weak
  have x : Seq Γ (mem 31 3) := Seq.top.weak.weak
  have t : Seq Γ (Endpoint.trans 4) := Seq.top.weak.weak.weak
  have e : Seq Γ OpenB.elementary := Seq.top.weak.weak.weak.weak
  have m := ((Seq.mp.liftTree AtomicClause.derive).mp e).first
  have h := (Seq.mp.liftTree WitnessTransfer.derive).mp e
  have z : Seq Γ (imp (query 5 31 41) (mem 41 4)) :=
    (m.second.inst 31 (by decide)).inst 41 (by decide)
  have b : Seq Γ (imp (mem 42 41) (mem 42 4)) := by
    have w : Seq Γ (all 40 (imp (mem 40 4) (all 42 (imp (mem 42 40) (mem 42 4))))) :=
      Alpha.convert t (by decide)
    exact ((w.inst 41 (by decide)).mp (z.mp q)).spec
  have g : Seq (mem 42 41::Γ) points := Seq.pair m.weak (Seq.pair x.weak
    (Seq.pair q.weak (Seq.pair u.weak (Seq.pair (b.weak.mp Seq.top) (z.mp q).weak))))
  have w := ((Seq.mp.liftTree reflectMember).mp h).weak.mp g
  have d : Seq Γ goal := Seq.deny Seq.top w
  have a : Seq Γ (vacuous 41) := Alpha.convert (Seq.gen 42 d (fresh (by decide +kernel))) (by decide)
  have v := Seq.gen 31 (Seq.gen 41 a.intro.intro.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))
  exact v.intro.intro.proof

end LTF.UG3.Empty

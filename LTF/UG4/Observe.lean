import LTF.UG4.Atoms

/-! Evaluate the same internal code in both models.  The value of the
third coordinate comes from the totality of each particular assignment.
The two values need not be identified. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
open Shape (positive negative)
set_option maxRecDepth 8192

private def filled (v r s x y : Nat) :=
  conj (model v r) (conj (maps s 6 v) (names s x y 62))

private def value (s : Nat) := conj (query s 23 62)
  (all 38 (imp (query s 23 38) (eq 62 38)))

private def sourceValue : Seq [tests] (ex 62 (filled 3 8 10 31 32)) := by
  have h : Seq [tests] tests := Seq.top
  have t : Seq [tests] source := h.second.second.second.first
  have n := (Seq.mp.liftTree number23.intro.proof).mp h.first
  have m : Seq [tests] (imp (mem 23 6) (ex 37 (conj (query 10 23 37)
      (all 38 (imp (query 10 23 38) (eq 37 38)))))) :=
    t.first.first.second.inst 23 (by decide)
  have a : Seq [tests] (ex 62 (value 10)) := Alpha.convert (m.mp n) (by decide)
  apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide)
  have b : Seq [value 10,tests] (value 10) := Seq.top
  exact Seq.witness 62 (Seq.pair h.second.first.weak (Seq.pair t.first.weak
    (Seq.pair t.second.first.weak (Seq.pair t.second.second.weak b.first))))

private def targetValue : Seq [tests] (ex 62 (filled 4 9 11 41 42)) := by
  have h : Seq [tests] tests := Seq.top
  have t : Seq [tests] target := h.second.second.second.second
  have n := (Seq.mp.liftTree number23.intro.proof).mp h.first
  have m : Seq [tests] (imp (mem 23 6) (ex 37 (conj (query 11 23 37)
      (all 38 (imp (query 11 23 38) (eq 37 38)))))) :=
    t.first.first.second.inst 23 (by decide)
  have a : Seq [tests] (ex 62 (value 11)) := Alpha.convert (m.mp n) (by decide)
  apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide)
  have b : Seq [value 11,tests] (value 11) := Seq.top
  exact Seq.witness 62 (Seq.pair h.second.second.first.weak (Seq.pair t.first.weak
    (Seq.pair t.second.first.weak (Seq.pair t.second.second.weak b.first))))

private def positive3 : Rule (verified 22 (positive 60 61))
    (all 62 (imp (filled 3 8 10 31 32) (iff (query 8 22 10) (positive 31 32)))) := by
  have t : Seq [verified 22 (positive 60 61)] (verified 22 (positive 60 61)) := Seq.top
  have d : Seq [verified 22 (positive 60 61)]
      (all 62 (imp (filled 3 8 10 31 32) (iff (query 8 22 10) (positive 31 32)))) :=
    ((((t.inst 3 (by decide +kernel)).inst 8 (by decide +kernel)).spec).inst 31
      (by decide +kernel)).inst 32 (by decide +kernel)
  exact d.intro.proof

private def negative3 : Rule (verified 22 (negative 60 61))
    (all 62 (imp (filled 3 8 10 31 32) (iff (query 8 22 10) (negative 31 32)))) := by
  have t : Seq [verified 22 (negative 60 61)] (verified 22 (negative 60 61)) := Seq.top
  have d : Seq [verified 22 (negative 60 61)]
      (all 62 (imp (filled 3 8 10 31 32) (iff (query 8 22 10) (negative 31 32)))) :=
    ((((t.inst 3 (by decide +kernel)).inst 8 (by decide +kernel)).spec).inst 31
      (by decide +kernel)).inst 32 (by decide +kernel)
  exact d.intro.proof

private def positive4 : Rule (verified 22 (positive 60 61))
    (all 62 (imp (filled 4 9 11 41 42) (iff (query 9 22 11) (positive 41 42)))) := by
  have t : Seq [verified 22 (positive 60 61)] (verified 22 (positive 60 61)) := Seq.top
  have d : Seq [verified 22 (positive 60 61)]
      (all 62 (imp (filled 4 9 11 41 42) (iff (query 9 22 11) (positive 41 42)))) :=
    ((((t.inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).inst 11 (by decide +kernel)).inst 41
      (by decide +kernel)).inst 42 (by decide +kernel)
  exact d.intro.proof

private def negative4 : Rule (verified 22 (negative 60 61))
    (all 62 (imp (filled 4 9 11 41 42) (iff (query 9 22 11) (negative 41 42)))) := by
  have t : Seq [verified 22 (negative 60 61)] (verified 22 (negative 60 61)) := Seq.top
  have d : Seq [verified 22 (negative 60 61)]
      (all 62 (imp (filled 4 9 11 41 42) (iff (query 9 22 11) (negative 41 42)))) :=
    ((((t.inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).inst 11 (by decide +kernel)).inst 41
      (by decide +kernel)).inst 42 (by decide +kernel)
  exact d.intro.proof

private def observe {p q r : Formula}
    (a : Rep p)
    (l : Rule (verified 22 p)
      (all 62 (imp (filled 3 8 10 31 32) (iff (query 8 22 10) q))))
    (m : Rule (verified 22 p)
      (all 62 (imp (filled 4 9 11 41 42) (iff (query 9 22 11) r))))
    (f : clean 62 [token 22 p,tests] = true := by decide +kernel)
    (g : q.occurs 62 = false := by decide +kernel)
    (u : r.occurs 62 = false := by decide +kernel) :
    Rule data (codeFor q r) := by
  let Γ := [token 22 p,tests]
  have h : Seq Γ (token 22 p) := Seq.top
  have i := ((Seq.mp.liftTree l).mp h.second).spec
  have j := ((Seq.mp.liftTree m).mp h.second).spec
  have k := Seq.obtainEx sourceValue.weak (i.weak.mp Seq.top)
    (clearSlots f) (by simp [iff,conj,occurs,g,show (query 8 22 10).occurs 62 = false from by decide])
  have t := Seq.obtainEx targetValue.weak (j.weak.mp Seq.top)
    (clearSlots f) (by simp [iff,conj,occurs,u,show (query 9 22 11).occurs 62 = false from by decide])
  have z : Seq Γ (codeFor q r) := Seq.witness 22 (Seq.pair h.first (Seq.pair k t))
  have w : Seq [tests] (ex 22 (token 22 p)) := (Seq.mp.liftTree a).mp Seq.top.first
  have e := Seq.obtainEx w z (clearSlots (by decide +kernel)) (by simp [codeFor,ex,occurs])
  exact cut Syntax.project e.intro.proof

def observeHit (a : Rep (positive 60 61)) : Shape.HitTest :=
  observe a positive3 positive4

def observeAbsence (a : Rep (negative 60 61)) : Shape.AbsenceTest :=
  observe a negative3 negative4

#check observeHit
#print axioms observeHit
#check observeAbsence
#print axioms observeAbsence
end LTF.UG4.Transfer.Syntax

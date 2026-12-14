import LTF.UG1.RelAtoms

/-! A one-coordinate update at an old index commutes with padding
provided the replacement passes the membership guard. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace RelSyntax
open Coordinate (total single singleAt)

def guardValue (t : Nat) := ex 45 (ex 46
  (conj (query t 54 45) (conj (query t 100 46) (mem 45 46))))
def padData (s t d v : Nat) := conj (succAt 100 70) (conj (mem 54 100)
  (conj (all 37 (imp (mem 37 d) (mem 37 v))) (validPair s t d v)))
def largeStep (t v : Nat) := conj (update t 48 54 70 v) (guardValue 48)
def smallStep (s d : Nat) := update s 47 54 100 d

private def source := padData 104 74 30 84
private def extended := largeStep 74 84
private def localStep := smallStep 104 30
private def paired := padded 47 48 30 84

private def oldIndex : Rule (succAt 100 70) (all 36 (inclusion 36)) := by
  have h : Seq [succAt 100 70] (succAt 100 70) := Seq.top
  have i : Seq [succAt 100 70] (succMember 36) := h.inst 36 (by decide +kernel)
  have t : Seq [succAt 100 70] (inclusion 36) :=
    Seq.intro (i.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top)))
  exact (Seq.gen 36 t (clearSlots (by decide +kernel))).intro.proof

private def lastFixed : Rule source (imp extended (query 48 100 30)) := by
  let Γ := [extended,source]
  have h : Seq Γ source := Seq.top.weak
  have e : Seq Γ extended := Seq.top
  have k : Seq Γ (imp (conj (neg (eq 100 54)) (query 74 100 30)) (query 48 100 30)) :=
    (e.first.second.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have f : Seq Γ (neg (mem 54 54)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 54 (by decide +kernel)
  have a : Seq (eq 100 54::Γ) (eq 100 54) := Seq.top
  have n := Seq.deny (eqMove a h.second.first.weak rfl) f.weak
  exact (k.mp (Seq.pair n h.second.second.second.second.second.first)).intro.intro.proof

private def chosen := ex 45 (conj (query 48 54 45) (mem 45 30))
private def selected : Rule source (imp extended chosen) := by
  let Γ := [extended,source]
  have h : Seq Γ source := Seq.top.weak
  have e : Seq Γ extended := Seq.top
  have l := ((Seq.mp.liftTree lastFixed).mp h).mp e
  have a := (Seq.mp.liftTree newIndex).mp h.first
  have u : Seq Γ (imp (total 48 70) (single 48 70)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 48 (by decide +kernel)).inst 70 (by decide +kernel)
  have i : Seq Γ (imp (mem 100 70) (singleAt 48 100)) :=
    (u.mp e.first.first.first.second).inst 100 (by decide +kernel)
  have k : Seq Γ (imp (query 48 100 46) (imp (query 48 100 30) (eq 46 30))) :=
    ((i.mp a).inst 46 (by decide +kernel)).inst 30 (by decide +kernel)
  have z : Seq Γ chosen := by
    apply Seq.obtainEx e.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (query 48 54 45) (conj (query 48 100 46) (mem 45 46))
    have w : Seq (p::ex 46 p::Γ) p := Seq.top
    have d := (k.weak.weak.mp w.second.first).mp l.weak.weak
    exact Seq.witness 45 (Seq.pair w.first (eqMove d w.second.second rfl))
  exact z.intro.intro.proof

private def inSet (i : Nat) := ex 45 (conj (query 48 i 45) (mem 45 30))

private def each : Rule source (imp extended (imp (mem 36 100) (inSet 36))) := by
  let Γ := [mem 36 100,extended,source]
  have h : Seq Γ source := Seq.top.weak.weak
  have e : Seq Γ extended := Seq.top.weak
  have t := h.second.second.second
  have x : Seq Γ (imp (mem 36 100) (all 38 (iff (query 104 36 38) (query 74 36 38)))) :=
    t.second.second.second.inst 36 (by decide +kernel)
  have a : Seq Γ (iff (query 104 36 45) (query 74 36 45)) := (x.mp Seq.top).inst 45 (by decide +kernel)
  have r : Seq Γ (imp (query 104 36 45) (mem 45 30)) :=
    t.first.second.spec.inst 45 (by decide +kernel)
  have f : Seq Γ (imp (conj (neg (eq 36 54)) (query 74 36 45)) (query 48 36 45)) :=
    e.first.second.spec.inst 45 (by decide +kernel)
  have y : Seq Γ (ex 45 (query 104 36 45)) := by
    have v : Seq Γ (ex 37 (query 104 36 37)) := by
      apply Seq.obtainEx (t.first.first.second.spec.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
      exact Seq.witness 37 Seq.top.first
    exact fastConvert v (by decide +kernel)
  have b : Seq (neg (eq 36 54)::Γ) (inSet 36) := by
    apply Seq.obtainEx y.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have q : Seq (query 104 36 45::neg (eq 36 54)::Γ) (query 74 36 45) :=
      a.first.weak.weak.mp Seq.top
    exact Seq.witness 45 (Seq.pair (f.weak.weak.mp (Seq.pair Seq.top.weak q))
      (r.weak.weak.mp Seq.top))
  have d := ((Seq.mp.liftTree selected).mp h).mp e
  have c : Seq (eq 36 54::Γ) (inSet 36) := back (i := 36) (j := 54) Seq.top d.weak (by decide +kernel)
  exact (splitCase (Seq.self (neg (eq 36 54))) c b).intro.intro.intro.proof

private def restrictedTuple := trimmed 48 100 47

private def bounded : Rule source (imp extended (imp restrictedTuple (Tuple.maps 47 100 30))) := by
  let Γ := [query 47 36 37,restrictedTuple,extended,source]
  have h : Seq Γ source := Seq.top.weak.weak.weak
  have e : Seq Γ extended := Seq.top.weak.weak
  have c : Seq Γ restrictedTuple := Seq.top.weak
  have d : Seq Γ (domainAt 47 100 36 37) :=
    ((((Seq.mp.liftTree inputAt).inst 47 (by decide +kernel)).inst 100 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have m := (d.mp c.first).mp Seq.top
  have a : Seq Γ (imp (mem 36 100) (all 38 (iff (query 47 36 38) (query 48 36 38)))) :=
    c.second.inst 36 (by decide +kernel)
  have q : Seq Γ (iff (query 47 36 37) (query 48 36 37)) := (a.mp m).inst 37 (by decide +kernel)
  have u : Seq Γ (imp (total 48 70) (single 48 70)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 48 (by decide +kernel)).inst 70 (by decide +kernel)
  have i := ((Seq.mp.liftTree oldIndex).mp h.first).spec.mp m
  have v := (u.mp e.first.first.first.second).spec.mp i
  have k : Seq Γ (imp (query 48 36 45) (imp (query 48 36 37) (eq 45 37))) :=
    (v.inst 45 (by decide +kernel)).inst 37 (by decide +kernel)
  have b : Seq Γ (mem 37 30) := by
    apply Seq.obtainEx ((((Seq.mp.liftTree each).mp h).mp e).mp m) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (query 48 36 45) (mem 45 30)
    have w : Seq (p::Γ) p := Seq.top
    have j := (k.weak.mp w.first).mp (q.first.weak.mp Seq.top.weak)
    exact eqMove j w.second rfl
  have r := Seq.gen 36 (Seq.gen 37 b.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (Seq.pair Seq.top.first r).intro.intro.intro.proof

private def sameOutside : Rule source (imp extended (imp restrictedTuple (off 104 47 54))) := by
  let g := conj (neg (eq 36 54)) (query 104 36 37)
  let Γ := [g,restrictedTuple,extended,source]
  have h : Seq Γ source := Seq.top.weak.weak.weak
  have e : Seq Γ extended := Seq.top.weak.weak
  have c : Seq Γ restrictedTuple := Seq.top.weak
  have i : Seq Γ g := Seq.top
  have t := h.second.second.second
  have d : Seq Γ (domainAt 104 100 36 37) :=
    ((((Seq.mp.liftTree inputAt).inst 104 (by decide +kernel)).inst 100 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have m := (d.mp t.first.first).mp i.second
  have a : Seq Γ (imp (mem 36 100) (all 38 (iff (query 47 36 38) (query 48 36 38)))) :=
    c.second.inst 36 (by decide +kernel)
  have q : Seq Γ (iff (query 47 36 37) (query 48 36 37)) := (a.mp m).inst 37 (by decide +kernel)
  have x : Seq Γ (imp (mem 36 100) (all 38 (iff (query 104 36 38) (query 74 36 38)))) :=
    t.second.second.second.inst 36 (by decide +kernel)
  have b : Seq Γ (iff (query 104 36 37) (query 74 36 37)) := (x.mp m).inst 37 (by decide +kernel)
  have z := q.second.mp (e.first.second.spec.spec.mp (Seq.pair i.first (b.first.mp i.second)))
  have r := Seq.gen 36 (Seq.gen 37 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact r.intro.intro.intro.proof

def down (s t d v : Nat) := imp (padData s t d v) (imp (largeStep t v)
  (ex 47 (conj (smallStep s d) (padded 47 48 d v))))

def projectUpdate : Tree (down 104 74 30 84) := by
  let Γ := [extended,source]
  have h : Seq Γ source := Seq.top.weak
  have e : Seq Γ extended := Seq.top
  have i := (Seq.mp.liftTree oldIndex).mp h.first
  have f := Seq.gen 36 (Seq.intro (e.first.first.first.second.spec.weak.mp
    (i.spec.weak.mp Seq.top))) (clearSlots (by decide +kernel))
  have v : Seq Γ (imp (total 48 100) (ex 53 (trimmed 48 100 53))) :=
    ((Seq.mp.liftTree (Tree.generalize 52 (Tree.generalize 51 Rel.trim))).inst 48
      (by decide +kernel)).inst 100 (by decide +kernel)
  have y : Seq Γ (ex 47 restrictedTuple) := fastConvert (v.mp f) (by decide +kernel)
  have l := ((Seq.mp.liftTree lastFixed).mp h).mp e
  have a := ((Seq.mp.liftTree sameOutside).mp h).mp e
  have b := ((Seq.mp.liftTree bounded).mp h).mp e
  have z : Seq Γ (ex 47 (conj localStep paired)) := by
    apply Seq.obtainEx y _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have g := Seq.pair (b.weak.mp Seq.top) (a.weak.mp Seq.top)
    exact Seq.witness 47 (Seq.pair g (Seq.pair e.first.first.weak (Seq.pair l.weak Seq.top.second)))
  exact z.intro.intro.proof

private def accepted : Rule source (imp localStep (imp paired (guardValue 48))) := by
  let Γ := [paired,localStep,source]
  have h : Seq Γ source := Seq.top.weak.weak
  have u : Seq Γ localStep := Seq.top.weak
  have p : Seq Γ paired := Seq.top
  have a : Seq Γ (imp (mem 54 100) (all 38 (iff (query 47 54 38) (query 48 54 38)))) :=
    p.second.second.inst 54 (by decide +kernel)
  have b : Seq Γ (iff (query 47 54 45) (query 48 54 45)) :=
    (a.mp h.second.first).inst 45 (by decide +kernel)
  have r : Seq Γ (imp (query 47 54 45) (mem 45 30)) :=
    (u.first.second.inst 54 (by decide +kernel)).inst 45 (by decide +kernel)
  let body := conj (query 47 54 37) (all 38 (imp (query 47 54 38) (eq 37 38)))
  have c : Seq Γ (imp (mem 54 100) (ex 37 body)) :=
    u.first.first.second.inst 54 (by decide +kernel)
  have d : Seq Γ (ex 37 (query 47 54 37)) := by
    apply Seq.obtainEx (c.mp h.second.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 Seq.top.first
  have e : Seq Γ (ex 45 (query 47 54 45)) := fastConvert d (by decide +kernel)
  have z : Seq Γ (guardValue 48) := by
    apply Seq.obtainEx e _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 45 (existsAt 30 (Seq.pair (b.first.weak.mp Seq.top)
      (Seq.pair p.second.first.weak (r.weak.mp Seq.top))) (by decide +kernel))
  exact z.intro.intro.intro.proof

private def forwardOff : Rule source (imp localStep (imp paired (off 74 48 54))) := by
  let g := conj (neg (eq 36 54)) (query 74 36 37)
  let Γ := [g,paired,localStep,source]
  have h : Seq Γ source := Seq.top.weak.weak.weak
  have u : Seq Γ localStep := Seq.top.weak.weak
  have p : Seq Γ paired := Seq.top.weak
  have i : Seq Γ g := Seq.top
  have t := h.second.second.second.second
  have d : Seq Γ (domainAt 74 70 36 37) :=
    ((((Seq.mp.liftTree inputAt).inst 74 (by decide +kernel)).inst 70 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have m := (d.mp t.first.first).mp i.second
  have s : Seq Γ (succMember 36) := h.first.inst 36 (by decide +kernel)
  have a : Seq (mem 36 100::Γ) (query 48 36 37) := by
    have x : Seq Γ (imp (mem 36 100) (all 38 (iff (query 104 36 38) (query 74 36 38)))) :=
      t.second.second.inst 36 (by decide +kernel)
    have y : Seq Γ (imp (mem 36 100) (all 38 (iff (query 47 36 38) (query 48 36 38)))) :=
      p.second.second.inst 36 (by decide +kernel)
    have f : Seq (mem 36 100::Γ) (iff (query 104 36 37) (query 74 36 37)) :=
      (x.weak.mp Seq.top).inst 37 (by decide +kernel)
    have k : Seq (mem 36 100::Γ) (iff (query 47 36 37) (query 48 36 37)) :=
      (y.weak.mp Seq.top).inst 37 (by decide +kernel)
    exact k.first.mp (u.second.spec.spec.weak.mp (Seq.pair i.first.weak (f.second.mp i.second.weak)))
  have b : Seq (eq 36 100::Γ) (query 48 36 37) := by
    have e : Seq (eq 36 100::Γ) (eq 36 100) := Seq.top
    have w := (Seq.mp.liftTree newIndex).mp h.first
    have l : Seq Γ (imp (total 74 70) (single 74 70)) :=
      ((Seq.mp.liftTree Coordinate.unique).inst 74 (by decide +kernel)).inst 70 (by decide +kernel)
    have r : Seq Γ (imp (mem 100 70) (singleAt 74 100)) :=
      (l.mp t.first.first.second).inst 100 (by decide +kernel)
    have k : Seq Γ (imp (query 74 100 30) (imp (query 74 100 37) (eq 30 37))) :=
      ((r.mp w).inst 30 (by decide +kernel)).inst 37 (by decide +kernel)
    have q : Seq (eq 36 100::Γ) (query 74 100 37) := eqMove e i.second.weak (by decide +kernel)
    have z : Seq (eq 36 100::Γ) (eq 30 37) :=
      (k.mp t.second.first).weak.mp q
    have lastValue : Seq (eq 36 100::Γ) (query 48 100 30) := p.second.first.weak
    have renamedValue : Seq (eq 36 100::Γ) (query 48 100 37) :=
      eqMove (x := 30) (y := 37) (p := query 48 100 30) z lastValue (by decide +kernel)
    exact back (p := query 48 36 37) (i := 36) (j := 100) e renamedValue (by decide +kernel)
  have v := splitCase (s.first.mp m) a b
  have r := Seq.gen 36 (Seq.gen 37 v.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact r.intro.intro.intro.proof

def up (s t d v : Nat) := imp (padData s t d v) (imp (smallStep s d)
  (ex 48 (conj (largeStep t v) (padded 47 48 d v))))

def extendUpdate : Tree (up 104 74 30 84) := by
  let Γ := [localStep,source]
  have h : Seq Γ source := Seq.top.weak
  have u : Seq Γ localStep := Seq.top
  have t := h.second.second.second.second
  have v : Seq Γ (imp (query 74 100 30) (mem 30 84)) :=
    (t.first.second.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have m : Seq Γ inside := Seq.pair (v.mp t.second.first) h.second.second.first
  have b : Seq Γ (imp (conj (succAt 100 70) (conj inside (Tuple.maps 47 100 30)))
      (ex 74 (padded 47 74 30 84))) :=
    (Seq.mp.liftTree (Tree.generalize 104 extendTuple)).inst 47 (by decide +kernel)
  have y : Seq Γ (ex 48 paired) :=
    fastConvert (b.mp (Seq.pair h.first (Seq.pair m u.first))) (by decide +kernel)
  have a := ((Seq.mp.liftTree forwardOff).mp h).mp u
  have g := ((Seq.mp.liftTree accepted).mp h).mp u
  have z : Seq Γ (ex 48 (conj extended paired)) := by
    apply Seq.obtainEx y _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have p : Seq (paired::Γ) paired := Seq.top
    have l := Seq.pair p.first (a.weak.mp p)
    exact Seq.witness 48 (Seq.pair (Seq.pair l (g.weak.mp p)) p)
  exact z.intro.intro.proof

end RelSyntax
end LTF.UG1.Rel

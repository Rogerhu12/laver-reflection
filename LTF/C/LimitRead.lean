import LTF.C.LimitTruth
import LTF.C.TupleUpdate

/-! Read the three tested codes at named coordinates. The intermediate
coordinate belongs to the structure by transitivity at the given
upper value. -/
namespace LTF.C.Hilbert.C2.LimitCodes
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (maps)
set_option maxRecDepth 8192

private theorem free {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def input (v r : Nat) := conj Three.facts (conj (transitive v) (evaluations v r))
def start (s v : Nat) := conj (maps s 6 v) (query s 20 50)
def two (s v : Nat) := conj (start s v) (query s 21 51)
def three (s v : Nat) := conj (two s v) (query s 23 52)
def near (a b : Nat) := conj (mem b a) (mem a 50)
def gap (a : Nat) := ex 52 (near 52 a)
def hit (a : Nat) := mem a 50
def top (a : Nat) := conj (hit a) (neg (gap a))
def nonempty := ex 51 (hit 51)
def missing := ex 51 (top 51)

private def readAt (i j : Nat) := all 50 (all 51 (all 52
  (imp (conj (mem i 6) (mem j 6)) (imp (Coordinate.total 50 6)
    (imp (conj (query 50 i 51) (query 50 j 52)) (iff (value 50 i j) (mem 51 52)))))))
private def reading (i j : Nat) := all 55 (all 56 (all 57
  (imp (conj (mem i 6) (mem j 6)) (imp (Coordinate.total 55 6)
    (imp (conj (query 55 i 56) (query 55 j 57)) (iff (value 55 i j) (mem 56 57)))))))
private def readRule : Tree (all 53 (all 54 (reading 53 54))) := by
  let d := Tree.generalize 20 (Tree.generalize 21 Coordinate.read)
  have h : Seq [] (readAt 53 54) := ((Seq.mp.liftTree d).inst 53 (by decide)).inst 54 (by decide)
  have u := (Seq.mp.liftTree (Alpha.sound 3 (readAt 53 54) (reading 53 54) (by decide +kernel))).mp h
  exact Tree.generalize 53 (Tree.generalize 54 u.proof)

private def under : Rule (input 3 8) (imp (start 10 3) (all 52 (imp (mem 52 50) (mem 52 3)))) := by
  let Γ := [start 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (start 10 3) := Seq.top
  have a : Seq Γ (imp (query 10 20 50) (mem 50 3)) :=
    (s.first.second.inst 20 (by decide)).inst 50 (by decide)
  have k := (h.second.first.inst 50 (by decide)).mp (a.mp s.second)
  exact (Alpha.convert k (q:=all 52 (imp (mem 52 50) (mem 52 3))) (by decide)).intro.intro.proof

private def firstTest : Rule (input 3 8) (imp (two 10 3) (iff (query 8 60 10) (hit 51))) := by
  let Γ := [two 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (two 10 3) := Seq.top
  have a := h.first.second
  have m := s.first.first
  have d := (h.second.second.spec.mp m).first
  have k : Seq Γ (reading 21 20) := ((Seq.mp.liftTree readRule).inst 21 (by decide)).inst 20 (by decide)
  have u : Seq Γ (imp (conj (mem 21 6) (mem 20 6)) (imp (Coordinate.total 10 6)
      (imp (conj (query 10 21 51) (query 10 20 50)) (iff (value 10 21 20) (mem 51 50))))) :=
    ((k.inst 10 (by decide)).inst 51 (by decide)).inst 50 (by decide)
  have v := ((u.mp (Seq.pair a.second.first a.first)).mp m.first.second).mp (Seq.pair s.second s.first.second)
  exact (chain d v).intro.intro.proof

private def thirdTest : Rule (input 3 8) (imp (three 10 3) (iff (query 8 65 10) (near 52 51))) := by
  let Γ := [three 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (three 10 3) := Seq.top
  have x := h.first.second
  have m := s.first.first.first
  have d := (h.second.second.spec.mp m).second.first
  have a : Seq Γ (reading 21 23) := ((Seq.mp.liftTree readRule).inst 21 (by decide)).inst 23 (by decide)
  have b : Seq Γ (reading 23 20) := ((Seq.mp.liftTree readRule).inst 23 (by decide)).inst 20 (by decide)
  have l := (((((a.inst 10 (by decide)).inst 51 (by decide)).inst 52 (by decide)).mp
    (Seq.pair x.second.first x.second.second.first)).mp m.first.second).mp (Seq.pair s.first.second s.second)
  have p : Seq Γ (imp (conj (mem 23 6) (mem 20 6)) (imp (Coordinate.total 10 6)
      (imp (conj (query 10 23 52) (query 10 20 50)) (iff (value 10 23 20) (mem 52 50))))) :=
    ((b.inst 10 (by decide)).inst 52 (by decide)).inst 50 (by decide)
  have u := ((p.mp (Seq.pair x.second.second.first x.first)).mp m.first.second).mp
    (Seq.pair s.second s.first.first.second)
  exact (chain d (combine l u)).intro.intro.proof

def readBetween : Rule (input 3 8) (imp (two 10 3) (iff (witness 23 10 3 8 65) (gap 51))) := by
  let Γ := [two 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (two 10 3) := Seq.top
  have i := h.first.second.second.second.first
  have x := h.first.second.second.second.second
  have d : Seq Γ (imp (input 3 8) (imp (three 40 3) (iff (query 8 65 40) (near 52 51)))) :=
    (Seq.mp.liftTree (Tree.generalize 10 thirdTest)).inst 40 (by decide +kernel)
  have extend : Seq Γ (imp (update 23 10 3) (imp (query 40 23 52) (three 40 3))) := by
    let Δ := query 40 23 52::update 23 10 3::Γ
    have k : Seq Δ (update 23 10 3) := Seq.top.weak
    have b : Seq Δ (imp (conj (neg (eq 20 23)) (query 10 20 50)) (query 40 20 50)) :=
      (k.second.inst 20 (by decide)).inst 50 (by decide)
    have v := Seq.pair k.first (b.mp (Seq.pair x.second.first.weak.weak s.first.second.weak.weak))
    have c : Seq Δ (imp (conj (neg (eq 21 23)) (query 10 21 51)) (query 40 21 51)) :=
      (k.second.inst 21 (by decide)).inst 51 (by decide)
    have w := Seq.pair v (c.mp (Seq.pair x.second.second.weak.weak s.second.weak.weak))
    exact (Seq.pair w (Seq.top : Seq Δ (query 40 23 52))).intro.intro
  let pos := conj (update 23 10 3) (query 8 65 40)
  have f : Seq (pos::Γ) (gap 51) := by
    have t : Seq (pos::Γ) pos := Seq.top
    have u := (t.first.first.first.second.inst 23 (by decide)).mp i.weak
    let p := conj (query 40 23 37) (all 38 (imp (query 40 23 38) (eq 37 38)))
    have z : Seq (pos::Γ) (ex 52 (query 40 23 52)) :=
      Alpha.convert ((Seq.mp.liftTree (Stage.liftEx 37 (Seq.top (p:=p) (Γ:=[])).first.intro.proof)).mp u)
        (by decide)
    apply Seq.obtainEx z _ (free (by decide +kernel)) (by decide)
    have q := (extend.weak.weak.mp t.first.weak).mp (Seq.top : Seq (query 40 23 52::pos::Γ) (query 40 23 52))
    exact Seq.witness 52 (((d.mp h).weak.weak.mp q).first.mp t.second.weak)
  have b : Seq (near 52 51::Γ) (witness 23 10 3 8 65) := by
    have y : Seq (near 52 51::Γ) (near 52 51) := Seq.top
    have l := ((Seq.mp.liftTree under).mp h).mp s.first
    have v : Seq Γ (imp (mem 52 50) (mem 52 3)) := l.spec
    have g := v.weak.mp y.second
    have k : Seq Γ (imp (maps 10 6 3) (imp (mem 23 6) (imp (mem 52 3)
        (ex 40 (conj (update 23 10 3) (query 40 23 52)))))) :=
      ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 TupleUpdate.derive))).inst
        23 (by decide)).inst 52 (by decide)
    apply Seq.obtainEx (((k.mp s.first.first).mp i).weak.mp g) _ (free (by decide +kernel)) (by decide)
    let m := conj (update 23 10 3) (query 40 23 52)
    have j : Seq (m::near 52 51::Γ) m := Seq.top
    have e := (extend.weak.weak.mp j.first).mp j.second
    exact Seq.witness 40 (Seq.pair j.first (((d.mp h).weak.weak.mp e).second.mp y.weak))
  exact (Seq.pair (Height.unpack [40] f (by decide +kernel)).intro
    (Height.unpack [52] b (by decide +kernel)).intro).intro.intro.proof

private def lastTest : Rule (input 3 8) (imp (two 10 3) (iff (query 8 69 10) (top 51))) := by
  let Γ := [two 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (two 10 3) := Seq.top
  have m := (h.second.second.spec.mp s.first.first).second.second
  have a := ((Seq.mp.liftTree firstTest).mp h).mp s
  have d := ((Seq.mp.liftTree readBetween).mp h).mp s
  exact (chain m (combine a (invert d))).intro.intro.proof

def readMember : Rule (input 3 8) (imp (start 10 3) (iff (witness 21 10 3 8 60) (nonempty))) := by
  let Γ := [start 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (start 10 3) := Seq.top
  have i := h.first.second.second.first
  have x := h.first.second.second.second.second
  have d : Seq Γ (imp (input 3 8) (imp (two 40 3) (iff (query 8 60 40) (hit 51)))) :=
    (Seq.mp.liftTree (Tree.generalize 10 firstTest)).inst 40 (by decide +kernel)
  have extend : Seq Γ (imp (update 21 10 3) (imp (query 40 21 51) (two 40 3))) := by
    let Δ := query 40 21 51::update 21 10 3::Γ
    have k : Seq Δ (update 21 10 3) := Seq.top.weak
    have b : Seq Δ (imp (conj (neg (eq 20 21)) (query 10 20 50)) (query 40 20 50)) :=
      (k.second.inst 20 (by decide)).inst 50 (by decide)
    have v := Seq.pair k.first (b.mp (Seq.pair x.first.weak.weak s.second.weak.weak))
    exact (Seq.pair v (Seq.top : Seq Δ (query 40 21 51))).intro.intro
  let pos := conj (update 21 10 3) (query 8 60 40)
  have f : Seq (pos::Γ) (nonempty) := by
    have t : Seq (pos::Γ) pos := Seq.top
    have u := (t.first.first.first.second.inst 21 (by decide)).mp i.weak
    let p := conj (query 40 21 37) (all 38 (imp (query 40 21 38) (eq 37 38)))
    have z : Seq (pos::Γ) (ex 51 (query 40 21 51)) :=
      Alpha.convert ((Seq.mp.liftTree (Stage.liftEx 37 (Seq.top (p:=p) (Γ:=[])).first.intro.proof)).mp u)
        (by decide)
    apply Seq.obtainEx z _ (free (by decide +kernel)) (by decide)
    have q := (extend.weak.weak.mp t.first.weak).mp (Seq.top : Seq (query 40 21 51::pos::Γ) (query 40 21 51))
    exact Seq.witness 51 (((d.mp h).weak.weak.mp q).first.mp t.second.weak)
  have b : Seq (hit 51::Γ) (witness 21 10 3 8 60) := by
    have y : Seq (hit 51::Γ) (hit 51) := Seq.top
    have l := ((Seq.mp.liftTree under).mp h).mp s
    have v : Seq Γ (imp (mem 51 50) (mem 51 3)) := l.inst 51 (by decide)
    have g := v.weak.mp y
    have k : Seq Γ (imp (maps 10 6 3) (imp (mem 21 6) (imp (mem 51 3)
        (ex 40 (conj (update 21 10 3) (query 40 21 51)))))) :=
      ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 TupleUpdate.derive))).inst
        21 (by decide)).inst 51 (by decide)
    apply Seq.obtainEx (((k.mp s.first).mp i).weak.mp g) _ (free (by decide +kernel)) (by decide)
    let m := conj (update 21 10 3) (query 40 21 51)
    have j : Seq (m::hit 51::Γ) m := Seq.top
    have e := (extend.weak.weak.mp j.first).mp j.second
    exact Seq.witness 40 (Seq.pair j.first (((d.mp h).weak.weak.mp e).second.mp y.weak))
  exact (Seq.pair (Height.unpack [40] f (by decide +kernel)).intro
    (Height.unpack [51] b (by decide +kernel)).intro).intro.intro.proof

def readLast : Rule (input 3 8) (imp (start 10 3) (iff (witness 21 10 3 8 69) (missing))) := by
  let Γ := [start 10 3,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have s : Seq Γ (start 10 3) := Seq.top
  have i := h.first.second.second.first
  have x := h.first.second.second.second.second
  have d : Seq Γ (imp (input 3 8) (imp (two 40 3) (iff (query 8 69 40) (top 51)))) :=
    (Seq.mp.liftTree (Tree.generalize 10 lastTest)).inst 40 (by decide +kernel)
  have extend : Seq Γ (imp (update 21 10 3) (imp (query 40 21 51) (two 40 3))) := by
    let Δ := query 40 21 51::update 21 10 3::Γ
    have k : Seq Δ (update 21 10 3) := Seq.top.weak
    have b : Seq Δ (imp (conj (neg (eq 20 21)) (query 10 20 50)) (query 40 20 50)) :=
      (k.second.inst 20 (by decide)).inst 50 (by decide)
    have v := Seq.pair k.first (b.mp (Seq.pair x.first.weak.weak s.second.weak.weak))
    exact (Seq.pair v (Seq.top : Seq Δ (query 40 21 51))).intro.intro
  let pos := conj (update 21 10 3) (query 8 69 40)
  have f : Seq (pos::Γ) (missing) := by
    have t : Seq (pos::Γ) pos := Seq.top
    have u := (t.first.first.first.second.inst 21 (by decide)).mp i.weak
    let p := conj (query 40 21 37) (all 38 (imp (query 40 21 38) (eq 37 38)))
    have z : Seq (pos::Γ) (ex 51 (query 40 21 51)) :=
      Alpha.convert ((Seq.mp.liftTree (Stage.liftEx 37 (Seq.top (p:=p) (Γ:=[])).first.intro.proof)).mp u)
        (by decide)
    apply Seq.obtainEx z _ (free (by decide +kernel)) (by decide)
    have q := (extend.weak.weak.mp t.first.weak).mp (Seq.top : Seq (query 40 21 51::pos::Γ) (query 40 21 51))
    exact Seq.witness 51 (((d.mp h).weak.weak.mp q).first.mp t.second.weak)
  have b : Seq (top 51::Γ) (witness 21 10 3 8 69) := by
    have y : Seq (top 51::Γ) (top 51) := Seq.top
    have l := ((Seq.mp.liftTree under).mp h).mp s
    have v : Seq Γ (imp (mem 51 50) (mem 51 3)) := l.inst 51 (by decide)
    have g := v.weak.mp y.first
    have k : Seq Γ (imp (maps 10 6 3) (imp (mem 21 6) (imp (mem 51 3)
        (ex 40 (conj (update 21 10 3) (query 40 21 51)))))) :=
      ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 TupleUpdate.derive))).inst
        21 (by decide)).inst 51 (by decide)
    apply Seq.obtainEx (((k.mp s.first).mp i).weak.mp g) _ (free (by decide +kernel)) (by decide)
    let m := conj (update 21 10 3) (query 40 21 51)
    have j : Seq (m::top 51::Γ) m := Seq.top
    have e := (extend.weak.weak.mp j.first).mp j.second
    exact Seq.witness 40 (Seq.pair j.first (((d.mp h).weak.weak.mp e).second.mp y.weak))
  exact (Seq.pair (Height.unpack [40] f (by decide +kernel)).intro
    (Height.unpack [51] b (by decide +kernel)).intro).intro.intro.proof

#print axioms readBetween
#print axioms readMember
#print axioms readLast
end LTF.C.Hilbert.C2.LimitCodes

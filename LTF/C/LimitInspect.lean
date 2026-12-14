import LTF.C.LimitRead
import LTF.C.ConstantTuple
import LTF.C.MemberTest

/-! Compare both sides at the assignment selected by elementarity,
then eliminate the syntax, assignment, and truth graph witnesses. -/
namespace LTF.C.Hilbert.C2.LimitCodes
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (bundle maps comparison)
open Coordinate (inDomain graphs)
open WitnessTransfer (matchesAt allFormulas)
set_option maxRecDepth 8192

private theorem freshHere {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def has (a : Nat) := ex 51 (mem 51 a)
def between (a b : Nat) := ex 52 (conj (mem b 52) (mem 52 a))
def maximum (a : Nat) := ex 51 (conj (mem 51 a) (neg (between a 51)))
def observes (a b c d : Nat) := conj (iff (has a) (has c))
  (conj (iff (maximum a) (maximum c)) (iff (between a b) (between c d)))

private def tested (s v r a b : Nat) := conj (iff (witness 21 s v r 60) (has a))
  (conj (iff (witness 21 s v r 69) (maximum a)) (iff (witness 23 s v r 65) (between a b)))
private def tuple (s v a b : Nat) := conj (maps s 6 v) (Coordinate.name s a b)
private def compute : Rule (input 3 8) (imp (tuple 10 3 50 51) (tested 10 3 8 50 51)) := by
  let Γ := [tuple 10 3 50 51,input 3 8]
  have h : Seq Γ (input 3 8) := Seq.top.weak
  have t : Seq Γ (tuple 10 3 50 51) := Seq.top
  have a := Seq.pair t.first t.second.first
  have m := ((Seq.mp.liftTree readMember).mp h).mp a
  have n := ((Seq.mp.liftTree readLast).mp h).mp a
  have b := ((Seq.mp.liftTree readBetween).mp h).mp (Seq.pair a t.second.second)
  exact (Seq.pair m (Seq.pair n b)).intro.intro.proof

private def source : Rule (input 3 8) (imp (tuple 10 3 31 32) (tested 10 3 8 31 32)) := by
  let t := Tree.generalize 50 (Tree.generalize 51 compute)
  have d : Seq [] (imp (input 3 8) (imp (tuple 10 3 31 32) (tested 10 3 8 31 32))) :=
    ((Seq.mp.liftTree t).inst 31 (by decide +kernel)).inst 32 (by decide +kernel)
  exact d.proof

private def target : Rule (input 4 9) (imp (tuple 11 4 41 42) (tested 11 4 9 41 42)) := by
  let t := Tree.generalize 3 (Tree.generalize 8 (Tree.generalize 10
    (Tree.generalize 50 (Tree.generalize 51 compute))))
  have d : Seq [] (imp (input 4 9) (imp (tuple 11 4 41 42) (tested 11 4 9 41 42))) :=
    (((((Seq.mp.liftTree t).inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).inst 11
      (by decide +kernel)).inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  exact d.proof

private def pairData := conj valid (conj (input 3 8) (input 4 9))
private def common := conj (tuple 10 3 31 32) (tuple 11 4 41 42)
private def result := observes 31 32 41 42

private def readTogether : Rule pairData (imp common (imp allFormulas result)) := by
  let Γ := [allFormulas,common,pairData]
  have h : Seq Γ pairData := Seq.top.weak.weak
  have a : Seq Γ common := Seq.top.weak
  have f : Seq Γ allFormulas := Seq.top
  have x := ((Seq.mp.liftTree source).mp h.second.first).mp a.first
  have y := ((Seq.mp.liftTree target).mp h.second.second).mp a.second
  have i := h.second.first.first.second.second
  have m := ((f.inst 21 (by decide)).inst 60 (by decide)).mp (Seq.pair i.first h.first.first)
  have n := ((f.inst 21 (by decide)).inst 69 (by decide)).mp (Seq.pair i.first h.first.second.second)
  have b := ((f.inst 23 (by decide)).inst 65 (by decide)).mp (Seq.pair i.second.first h.first.second.first)
  have r := chain (flip x.first) (chain m y.first)
  have s := chain (flip x.second.first) (chain n y.second.first)
  have t := chain (flip x.second.second) (chain b y.second.second)
  exact (Seq.pair r (Seq.pair s t)).intro.intro.intro.proof

private def side := conj pairData (conj matchesAt MemberTest.base)
private def atSource : Rule side (imp (tuple 10 3 31 32) result) := by
  let Γ := [tuple 10 3 31 32,side]
  have h : Seq Γ side := Seq.top.weak
  have x : Seq Γ (tuple 10 3 31 32) := Seq.top
  have u := h.second.first.spec.mp x.first
  have i := h.first.second.first.first.second
  have b := h.second.second
  have m := ((Seq.mp.liftTree Coordinate.move).mp x.first.first.second).mp b.first.first.second
  have d : Seq Γ result := by
    apply Seq.obtainEx u _ (freshHere (by decide +kernel)) (by decide)
    let p := conj comparison allFormulas
    have t : Seq (p::Γ) p := Seq.top
    have k := (m.weak.mp t.first.second.first).mp (Seq.pair i.first.weak i.second.first.weak)
    have z := ((k.mp b.second.second.weak).mp x.second.weak).mp b.second.first.weak
    exact (((Seq.mp.liftTree readTogether).mp h.first.weak).mp
      (Seq.pair x.weak (Seq.pair t.first.first z))).mp t.second
  exact d.intro.intro.proof

private def getTuple : Rule Three.facts (imp inDomain (ex 10 (tuple 10 3 31 32))) := by
  let Γ := [inDomain,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak
  have p : Seq Γ inDomain := Seq.top
  have a := (Seq.mp.liftTree Geometry.Constant.assignment).mp p.first
  have k : Seq Γ (imp (maps 92 6 3) (imp (mem 21 6) (imp (mem 32 3)
      (ex 40 (conj (update 21 92 3) (query 40 21 32)))))) :=
    (((Seq.mp.liftTree (Tree.generalize 10 (Tree.generalize 30 (Tree.generalize 31 TupleUpdate.derive)))).inst
      92 (by decide)).inst 21 (by decide)).inst 32 (by decide)
  have v : Seq Γ (ex 10 (tuple 10 3 31 32)) := by
    apply Seq.obtainEx a _ (freshHere (by decide)) (by decide)
    let Δ := Geometry.Constant.result::Γ
    have c : Seq Δ Geometry.Constant.result := Seq.top
    have e := ((k.weak.mp c.first).mp h.second.second.first.weak).mp p.second.weak
    have l := (c.second.inst 20 (by decide)).mp h.second.first.weak
    apply Seq.obtainEx e _ (freshHere (by decide)) (by decide)
    let t := conj (update 21 92 3) (query 40 21 32)
    have w : Seq (t::Δ) t := Seq.top
    have g : Seq (t::Δ) (imp (conj (neg (eq 20 21)) (query 92 20 31)) (query 40 20 31)) :=
      (w.first.second.inst 20 (by decide)).inst 31 (by decide)
    have z := g.mp (Seq.pair h.second.second.second.second.first.weak.weak l.weak)
    exact Alpha.convert (Seq.witness 40 (Seq.pair w.first.first (Seq.pair z w.second))) (by decide +kernel)
  exact v.intro.intro.proof

private def useSide : Rule side result := by
  have h : Seq [side] side := Seq.top
  have k := ((Seq.mp.liftTree getTuple).mp h.first.second.first.first).mp h.second.second.second.second
  have v : Seq [side] result := Seq.obtainEx k (((Seq.mp.liftTree atSource).mp h).weak.mp Seq.top)
    (freshHere (by decide +kernel)) (by decide)
  exact v.intro.proof

def stages := conj (transitive 3) (transitive 4)
private def instanceData := conj WitnessTransfer.matrix (conj Three.facts (conj stages MemberTest.base))

private def onCodes : Rule instanceData (imp codes result) := by
  let Γ := [codes,instanceData]
  have h : Seq Γ instanceData := Seq.top.weak
  have s := (Seq.mp.liftTree project).mp h.first.first
  have a := h.second.first
  have k := (((Seq.mp.liftTree derive).mp s).mp a).mp (Seq.top : Seq Γ codes)
  have b := ((Seq.mp.liftTree readBoth).mp s).mp k.first
  have t := h.second.second.first
  have p : Seq Γ pairData := Seq.pair k.second (Seq.pair
    (Seq.pair a (Seq.pair t.first b.first)) (Seq.pair a (Seq.pair t.second b.second)))
  exact ((Seq.mp.liftTree useSide).mp
    (Seq.pair p (Seq.pair h.first.second h.second.second.second))).intro.intro.proof

private def onMatrix : Rule instanceData result := by
  have a : Seq [codes,instanceData] result := ⟨onCodes⟩
  have p := Height.unpack names a (by decide +kernel)
  exact (p.intro.mp (Seq.mp.liftTree create)).intro.proof

def assumptions := conj OpenB.elementary stages

private def useThree : Rule assumptions (imp graphs (imp Three.facts result)) := by
  let Γ := [Three.facts,graphs,assumptions]
  have h : Seq Γ assumptions := Seq.top.weak.weak
  have t : Seq Γ Three.facts := Seq.top
  have a := (Seq.mp.liftTree AtomicClause.derive).mp h.first
  have b := ((Seq.mp.liftTree MemberTest.domain).mp a.first).mp (Seq.top.weak : Seq Γ graphs)
  have n : Seq Γ AtomicClause.num := Alpha.convert t.first (by decide +kernel)
  have g := ((Seq.mp.liftTree WitnessTransfer.derive).mp h.first).spec.mp n
  have d : Seq (WitnessTransfer.matrix::Γ) result := (Seq.mp.liftTree onMatrix).mp
    (Seq.pair Seq.top (Seq.pair t.weak (Seq.pair h.second.weak b.weak)))
  exact ((Height.unpack [7,8,9] d (by decide +kernel)).intro.mp g).intro.intro.intro.proof

def transfer : Rule assumptions (imp graphs (observes 31 32 41 42)) := by
  have w : Seq [Three.facts,graphs,assumptions] result := ⟨useThree⟩
  have p := Height.unpack [20,21,23,6] w (by decide +kernel)
  exact (p.intro.mp (Seq.mp.liftTree Three.create)).intro.intro.proof

#check transfer
#print axioms transfer
end LTF.C.Hilbert.C2.LimitCodes

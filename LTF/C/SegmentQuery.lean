import LTF.C.HeightFibres
import LTF.C.Alpha
import LTF.C.LevelQuery
import LTF.C.PairExt

/-! Read a product cell of the column through the *same* cut and
Kuratowski pair in both directions. The pair must have a name distinct
from slot 7, which is bound inside the query on the old trace. -/
namespace LTF.C.Hilbert.SegmentQuery
open Formula
open Height (D F tests inSquare describes cell lookup pairAt available)
open HeightFibres (common)
open Descent (edge)

def hit (x : Nat) := conj common (conj (pairAt 13) (edge x 17 13))
def query (x : Nat) := ex 17 (ex 13 (hit x))
def bounds := tests D (all 17 (all 13 (imp (conj common (pairAt 13))
  (conj (mem 17 D) (mem 13 D)))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ctx := [inSquare D,describes D 3 F,bounds]
private def contact := conj (edge F 17 18) (mem 13 18)
private def item := conj (mem 13 18) (pairAt 13)

private def readAt : Seq ctx (imp (conj common (pairAt 13))
    (iff (edge 3 17 13) (ex 18 contact))) := by
  have d : Seq ctx (describes D 3 F) := Seq.top.weak
  have e : Seq ctx bounds := Seq.top.weak.weak
  have b := (e.spec.spec.mp Seq.top).spec.spec
  have t : Seq ctx (imp (conj (mem 17 D) (mem 13 D))
      (iff (edge 3 17 13) (ex 18 contact))) :=
    (d.inst 17 (by decide)).inst 13 (by decide)
  exact Seq.intro (t.weak.mp (b.weak.mp Seq.top))

private def toLookup : Seq ctx (imp (query 3) lookup) := by
  apply Seq.intro
  have a : Seq (query 3::ctx) (query 3) := Seq.top
  apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
  have b : Seq (ex 13 (hit 3)::query 3::ctx) (ex 13 (hit 3)) := Seq.top
  apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
  let Δ := hit 3::ex 13 (hit 3)::query 3::ctx
  have h : Seq Δ (hit 3) := Seq.top
  have u := (readAt.weak.weak.weak.mp (Seq.pair h.first h.second.first)).first.mp h.second.second
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  have k : Seq (contact::Δ) contact := Seq.top
  have p : Seq (contact::Δ) (ex 13 item) := Seq.witness 13 (Seq.pair k.second h.second.first.weak)
  have c : Seq (contact::Δ) (cell 18) := Alpha.convert p (by decide +kernel)
  exact Seq.witness 17 (Seq.witness 18 (Seq.pair (Seq.pair h.first.weak k.first) c))

private def fromLookup : Seq ctx (imp lookup (query 3)) := by
  apply Seq.intro
  have a : Seq (lookup::ctx) lookup := Seq.top
  apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
  let value := conj available (cell 18)
  have b : Seq (ex 18 value::lookup::ctx) (ex 18 value) := Seq.top
  apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
  let Δ := value::ex 18 value::lookup::ctx
  have h : Seq Δ value := Seq.top
  have p : Seq Δ (ex 13 item) := Alpha.convert h.second (by decide +kernel)
  apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
  have k : Seq (item::Δ) item := Seq.top
  have u := readAt.weak.weak.weak.weak.mp (Seq.pair h.first.first.weak k.second)
  have v := u.second.mp (Seq.witness 18 (Seq.pair h.first.second.weak k.first))
  exact Seq.witness 17 (Seq.witness 13 (Seq.pair h.first.first.weak (Seq.pair k.second v)))

def derive : Tree (imp bounds (imp (describes D 3 F) (tests D (iff (query 3) lookup)))) := by
  have a := Seq.gen 16 (Seq.pair toLookup fromLookup).intro (fresh (by decide))
  exact (Seq.gen 15 a (fresh (by decide))).intro.intro.proof

/-- Convert before specializing the coordinates. Slot 16 is bound
inside EntryCanon.query but is free in the target cell. -/
private def asCells : Tree (imp (LevelQuery.cells D) (tests D (cell D))) := by
  let Γ := [conj (mem 32 D) (mem 33 D),LevelQuery.cells D]
  have l : Seq Γ (LevelQuery.cells D) := Seq.top.weak
  have c : Seq Γ (all 20 (all 21 (all 22 (iff (EntryCanon.query 20 21 22)
      (edge 20 21 22))))) :=
    Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))
  have v : Seq Γ (iff (EntryCanon.query D 32 33) (edge D 32 33)) :=
    ((c.inst D (by decide)).inst 32 (by decide)).inst 33 (by decide)
  have d := v.first.mp (l.spec.spec.mp Seq.top)
  have a := Seq.gen 33 d.intro (fresh (by decide))
  have b := Seq.gen 32 a (fresh (by decide))
  have e : Seq [LevelQuery.cells D] (imp (inSquare D) (cell D)) :=
    (b.inst 15 (by decide)).inst 16 (by decide)
  exact (Seq.gen 15 (Seq.gen 16 e (fresh (by decide))) (fresh (by decide))).intro.proof

def rangeLaw := all 15 (all 17 (imp (edge Height.segments 15 17) (mem 17 D)))

/-- Pair closure puts some pair in D. Extensionality identifies that
pair with the very witness supplied by the product query. -/
def fromCells : Tree (imp (LevelQuery.cells D) (imp rangeLaw bounds)) := by
  let Γ := [conj common (pairAt 13),inSquare D,rangeLaw,LevelQuery.cells D]
  have h : Seq Γ (conj common (pairAt 13)) := Seq.top
  have r : Seq Γ rangeLaw := Seq.top.weak.weak
  have l : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak.weak
  have x := r.spec.spec.mp h.first.first
  have p := ((Seq.mp.liftTree asCells).mp l).spec.spec.mp Seq.top.weak
  have y : Seq Γ (mem 13 D) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    let m := conj (mem 7 D) (pairAt 7)
    have w : Seq (m::Γ) m := Seq.top
    have e := ((Seq.mp.liftTree PairExt.unique).mp w.second).mp h.second.weak
    exact ((Seq.ax (.eqChange 7 13 (mem 7 D) rfl)).mp e).mp w.first
  have a := Seq.gen 13 (Seq.pair x y).intro (fresh (by decide))
  have b := Seq.gen 17 a (fresh (by decide))
  have c := Seq.gen 16 b.intro (fresh (by decide))
  exact (Seq.gen 15 c (fresh (by decide))).intro.intro.proof

end LTF.C.Hilbert.SegmentQuery

import LTF.C.LevelQuery
import LTF.C.Ordered
import LTF.C.Transport

/-!
# Bounding a graph inside a larger level

An ordered pair presented as a member of the graph is identified by
extensionality with the pair supplied by closure of the smaller level.
Every graph member is thus in the smaller level. Subset closure in the
larger level puts the graph itself there.
-/
namespace LTF.C.Hilbert.BoundedGraph
open Formula Ordered
open Restriction (unordered)
open EntryCanon (query)

def subsetClosed := all 32 (imp (mem 32 31)
  (all 33 (imp (all 34 (imp (mem 34 33) (mem 34 32))) (mem 33 31))))

/-- Use 50 for the smaller level, leaving the local coordinate binders
32 and 33 of the pair closure test available. -/
def graph := all 36 (imp (mem 36 33)
  (ex 37 (ex 38 (conj (mem 37 50) (conj (mem 38 50) (op 36 37 38))))))

def input := conj subsetClosed (conj (mem 50 31) (conj (LevelQuery.cells 50) graph))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- Two descriptions with the same test for membership. -/
private def same {Γ : List Formula} {x y : Nat} {p : Formula}
    (e : Seq Γ (imp (all 2 (iff (mem 2 x) (mem 2 y))) (eq x y)))
    (f : Fresh 2 Γ) (l : Seq Γ (iff (mem 2 x) p)) (r : Seq Γ (iff (mem 2 y) p)) :
    Seq Γ (eq x y) :=
  e.mp (Seq.gen 2 (Seq.pair
    (Seq.intro (r.second.weak.mp (l.first.weak.mp Seq.top)))
    (Seq.intro (l.second.weak.mp (r.first.weak.mp Seq.top)))) f)

private def l := conj (unordered 17 32 32 19)
  (conj (unordered 18 32 33 19) (unordered 30 17 18 19))
private def r := conj (unordered 20 32 32 19)
  (conj (unordered 21 32 33 19) (unordered 31 20 21 19))
private def ctx := [r,l]
private def left : Seq ctx l := Seq.top.weak
private def right : Seq ctx r := Seq.top

private def innerOne : Seq ctx (eq 17 20) := by
  have e : Seq ctx (imp (all 2 (iff (mem 2 17) (mem 2 20))) (eq 17 20)) :=
    ((Seq.ax .ext).inst 17 (by decide)).inst 20 (by decide)
  exact same (p:=imp (neg (eq 2 32)) (eq 2 32)) e (fresh (by decide))
    (left.first.inst 2 (by decide)) (right.first.inst 2 (by decide))

private def innerTwo : Seq ctx (eq 18 21) := by
  have e : Seq ctx (imp (all 2 (iff (mem 2 18) (mem 2 21))) (eq 18 21)) :=
    ((Seq.ax .ext).inst 18 (by decide)).inst 21 (by decide)
  exact same (p:=imp (neg (eq 2 32)) (eq 2 33)) e (fresh (by decide))
    (left.second.first.inst 2 (by decide)) (right.second.first.inst 2 (by decide))

private def outer : Tree (imp l (imp r (eq 30 31))) := by
  have a : Seq ctx (unordered 30 20 18 19) :=
    eqMove innerOne left.second.second (by decide)
  have b : Seq ctx (unordered 30 20 21 19) := eqMove innerTwo a (by decide)
  have e : Seq ctx (imp (all 2 (iff (mem 2 30) (mem 2 31))) (eq 30 31)) :=
    ((Seq.ax .ext).inst 30 (by decide)).inst 31 (by decide)
  have d := same (p:=imp (neg (eq 2 20)) (eq 2 21)) e (fresh (by decide))
    (b.inst 2 (by decide)) (right.second.second.inst 2 (by decide))
  exact d.intro.intro.proof

/-- Uniqueness of the set encoding a given ordered pair, including
the case when the two specified coordinates coincide. -/
def unique : Tree (imp (op 30 32 33) (imp (op 31 32 33) (eq 30 31))) := by
  let Δ := [op 31 32 33,op 30 32 33]
  have a : Seq Δ (op 30 32 33) := Seq.top.weak
  have t : Seq Δ (op 31 32 33) := Seq.top
  have b : Seq Δ (ex 20 (ex 21 r)) := Alpha.convert t (by decide)
  have d : Seq Δ (eq 30 31) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    have x : Seq (ex 18 l::Δ) (ex 18 l) := Seq.top
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak.weak _ (fresh (by decide)) (by decide)
    have y : Seq (ex 21 r::l::ex 18 l::Δ) (ex 21 r) := Seq.top
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree outer).mp Seq.top.weak.weak).mp Seq.top
  exact d.intro.intro.proof

private def identify : Tree (imp (op 16 37 38) (imp (op 34 37 38) (eq 16 34))) := by
  have u : Seq [] (all 30 (all 31 (all 32 (all 33
      (imp (op 30 32 33) (imp (op 31 32 33) (eq 30 31))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33 unique)))⟩
  exact ((((u.inst 16 (by decide)).inst 34 (by decide)).inst 37 (by decide)).inst
    38 (by decide)).proof

private def item := conj (mem 37 50) (conj (mem 38 50) (op 34 37 38))

/-- The witness obtained from pair closure belongs to 50. Identify it
with the actual member of the graph before making the substitution. -/
private def inside : Tree (imp (LevelQuery.cells 50) (imp item (mem 34 50))) := by
  let Δ := [item,LevelQuery.cells 50]
  have h : Seq Δ (LevelQuery.cells 50) := Seq.top.weak
  have t : Seq Δ item := Seq.top
  have k : Seq Δ (imp (conj (mem 37 50) (mem 38 50)) (query 50 37 38)) :=
    (h.inst 37 (by decide)).inst 38 (by decide)
  have d : Seq Δ (mem 34 50) := by
    apply Seq.obtainEx (k.mp (Seq.pair t.first t.second.first)) _ (fresh (by decide)) (by decide)
    let p := conj (mem 16 50) (op 16 37 38)
    have a : Seq (p::Δ) p := Seq.top
    have e := ((Seq.mp.liftTree identify).mp a.second).mp t.second.second.weak
    exact eqMove e a.first rfl
  exact d.intro.intro.proof

def included : Tree (imp (LevelQuery.cells 50) (imp graph
    (all 34 (imp (mem 34 33) (mem 34 50))))) := by
  let Δ := [mem 34 33,graph,LevelQuery.cells 50]
  have h : Seq Δ graph := Seq.top.weak
  have c : Seq Δ (LevelQuery.cells 50) := Seq.top.weak.weak
  have k : Seq Δ (imp (mem 34 33) (ex 37 (ex 38 item))) := h.inst 34 (by decide)
  have d : Seq Δ (mem 34 50) := by
    apply Seq.obtainEx (k.mp Seq.top) _ (fresh (by decide)) (by decide)
    have t : Seq (ex 38 item::Δ) (ex 38 item) := Seq.top
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree inside).mp c.weak.weak).mp Seq.top
  exact (Seq.gen 34 d.intro (fresh (by decide))).intro.intro.proof

def derive : Tree (imp input (mem 33 31)) := by
  have h : Seq [input] input := Seq.top
  have k : Seq [input] (imp (mem 50 31) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 50))) (mem 33 31)))) :=
    h.first.inst 50 (by decide)
  have b := h.second.second
  have s := ((Seq.mp.liftTree included).mp b.first).mp b.second
  exact ((k.mp h.second.first).spec.mp s).intro.proof

end LTF.C.Hilbert.BoundedGraph

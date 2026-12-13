import LTF.C.LevelSubset
import LTF.C.BoundedGraph
import LTF.C.Coordinate

/-! Restrict a graph that need not itself belong to the ambient rank
level. The cutoff 51 and the values over it are contained in a common
pair-closed set 50 belonging to the level 31. The restricted graph is
constructed by separation from 52, then placed in 31. -/
namespace LTF.C.Hilbert.Truncated
open Formula Ordered EntryCanon Coordinate
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

def coordinate (w : Nat) := conj (mem 37 51) (op w 37 38)
def keep (w : Nat) := ex 37 (ex 38 (coordinate w))
def definition := all 0 (iff (mem 0 53) (conj (mem 0 52) (keep 0)))
def bounds := all 37 (imp (mem 37 51) (conj (mem 37 50)
  (all 38 (imp (query 52 37 38) (mem 38 50)))))
def agrees := all 37 (imp (mem 37 51)
  (all 38 (iff (query 53 37 38) (query 52 37 38))))
def clean := all 36 (imp (mem 36 53) (keep 36))
def small := all 36 (imp (mem 36 53)
  (ex 37 (ex 38 (conj (mem 37 50) (conj (mem 38 50) (op 36 37 38))))))
def context := conj LevelSubset.input (conj (mem 50 31)
  (conj (LevelQuery.cells 50) bounds))
def result := conj definition (conj (mem 53 31) (conj clean agrees))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def separate : Tree (ex 53 definition) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 52) (keep 0))))) := h.inst 52 (by decide)
  exact (Alpha.convert z (q := ex 53 definition) (by decide)).proof

def lookup : Tree (imp definition agrees) := by
  let Γ := [mem 37 51,definition]
  have d : Seq Γ definition := Seq.top.weak
  have x : Seq Γ (mem 37 51) := Seq.top
  have a : Seq Γ (iff (mem 16 53) (conj (mem 16 52) (keep 16))) := d.inst 16 (by decide)
  have f : Seq Γ (imp (query 53 37 38) (query 52 37 38)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.witness 16 (Seq.pair (a.first.weak.weak.mp Seq.top.first).first Seq.top.second)
  have r : Seq Γ (imp (query 52 37 38) (query 53 37 38)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := conj (mem 16 52) (op 16 37 38) :: query 52 37 38 :: Γ
    have b : Seq Δ (conj (mem 16 52) (op 16 37 38)) := Seq.top
    have t : Seq Δ (keep 16) :=
      Seq.witness 37 (Seq.witness 38 (Seq.pair x.weak.weak b.second))
    exact Seq.witness 16 (Seq.pair (a.second.weak.weak.mp (Seq.pair b.first t)) b.second)
  have g := Seq.gen 38 (Seq.pair f r) (fresh (by decide))
  exact (Seq.gen 37 g.intro (fresh (by decide))).intro.proof

private def classify : Tree (imp definition (imp bounds (conj clean small))) := by
  let Γ := [mem 36 53,bounds,definition]
  have h : Seq Γ definition := Seq.top.weak.weak
  have b : Seq Γ bounds := Seq.top.weak
  have d : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (keep 36))) := h.inst 36 (by decide)
  have g := d.first.mp Seq.top
  have t : Seq Γ (ex 37 (ex 38 (conj (mem 37 50)
      (conj (mem 38 50) (op 36 37 38))))) := by
    apply Seq.obtainEx g.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := coordinate 36 :: ex 38 (coordinate 36) :: Γ
    have u : Seq Δ (coordinate 36) := Seq.top
    have v := b.spec.weak.weak.mp u.first
    have y : Seq Δ (query 52 37 38) := by
      have k := Seq.pair g.first.weak.weak u.second
      apply Seq.deny k.weak
      let p := all 16 (neg (conj (mem 16 52) (op 16 37 38)))
      have w : Seq (p::Δ) p := Seq.top
      exact w.inst 36 (by decide)
    exact Seq.witness 37 (Seq.witness 38
      (Seq.pair v.first (Seq.pair (v.second.spec.mp y) u.second)))
  have a := Seq.gen 36 g.second.intro (fresh (by decide))
  have c := Seq.gen 36 t.intro (fresh (by decide))
  exact (Seq.pair a c).intro.intro.proof

private def enter : Tree (imp context (imp definition result)) := by
  let Γ := [definition,context]
  have h : Seq Γ context := Seq.top.weak
  have d : Seq Γ definition := Seq.top
  have b := ((Seq.mp.liftTree classify).mp d).mp h.second.second.second
  have s := (Seq.mp.liftTree LevelSubset.derive).mp h.first
  have w : Seq Γ (imp (conj BoundedGraph.subsetClosed
      (conj (mem 50 31) (conj (LevelQuery.cells 50) small))) (mem 53 31)) :=
    (Seq.mp.liftTree (Tree.generalize 33 BoundedGraph.derive)).inst 53 (by decide)
  have n := w.mp (Seq.pair s (Seq.pair h.second.first (Seq.pair h.second.second.first b.second)))
  have a := (Seq.mp.liftTree lookup).mp d
  exact (Seq.pair d (Seq.pair n (Seq.pair b.first a))).intro.intro.proof

def derive : Tree (imp context (ex 53 result)) := by
  have d : Seq [context] (ex 53 result) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    exact Seq.witness 53 (((Seq.mp.liftTree enter).mp Seq.top.weak).mp Seq.top)
  exact d.intro.proof

def sentence := closed (imp context (ex 53 result))
def closedProof : Tree sentence := Tree.bindAll derive

end LTF.C.Hilbert.Truncated

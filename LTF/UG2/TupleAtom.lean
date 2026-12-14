import LTF.C.AtomicClause
import LTF.C.Tuple
import LTF.U1.Adjunction

/-! Pointwise evaluation in a single internal assignment. Both graph
queries imply their own domain guards by the ordered-pair condition. -/
namespace LTF.UG2.TupleAtom
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def atom (r : Nat → Nat → Formula) (s i j : Nat) :=
  ex 220 (ex 221 (conj (query s i 220) (conj (query s j 221) (r 220 221))))

def test (r : Nat → Nat → Formula) := imp (maps 210 6 3)
  (imp (query 210 222 224) (imp (query 210 223 225)
    (iff (atom r 210 222 223) (r 224 225))))

private def ctx := [query 210 223 225,query 210 222 224,maps 210 6 3]

private def single : Seq ctx (conj (imp (query 210 222 220) (eq 220 224))
    (imp (query 210 223 221) (eq 221 225))) := by
  have m : Seq ctx (maps 210 6 3) := Seq.top.weak.weak
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have g : Seq ctx (all 31 (all 32 (imp (maps 210 6 3)
      (imp (query 210 31 32) (mem 31 6))))) :=
    (((Seq.mp.liftTree t).inst 210 (by decide +kernel)).inst 6 (by decide +kernel)).inst 3 (by decide +kernel)
  have l : Seq ctx (imp (maps 210 6 3) (imp (query 210 222 224) (mem 222 6))) :=
    (g.inst 222 (by decide +kernel)).inst 224 (by decide +kernel)
  have r : Seq ctx (imp (maps 210 6 3) (imp (query 210 223 225) (mem 223 6))) :=
    (g.inst 223 (by decide +kernel)).inst 225 (by decide +kernel)
  have v : Seq ctx (imp (Coordinate.total 210 6) (Coordinate.single 210 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 210 (by decide +kernel)).inst 6 (by decide +kernel)
  have h := v.mp m.first.second
  have a : Seq ctx (imp (mem 222 6) (Coordinate.singleAt 210 222)) := h.inst 222 (by decide +kernel)
  have b : Seq ctx (imp (mem 223 6) (Coordinate.singleAt 210 223)) := h.inst 223 (by decide +kernel)
  have x : Seq ctx (query 210 222 224) := Seq.top.weak
  have y : Seq ctx (query 210 223 225) := Seq.top
  have i : Seq ctx (imp (query 210 222 220) (imp (query 210 222 224) (eq 220 224))) :=
    ((a.mp ((l.mp m).mp x)).inst 220 (by decide +kernel)).inst 224 (by decide +kernel)
  have j : Seq ctx (imp (query 210 223 221) (imp (query 210 223 225) (eq 221 225))) :=
    ((b.mp ((r.mp m).mp y)).inst 221 (by decide +kernel)).inst 225 (by decide +kernel)
  exact Seq.pair (Seq.intro ((i.weak.mp Seq.top).mp x.weak))
    (Seq.intro ((j.weak.mp Seq.top).mp y.weak))

private def existsAt {Γ : List Formula} {i : Nat} {p : Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def equals : Tree (test eq) := by
  let p := conj (query 210 222 220) (conj (query 210 223 221) (eq 220 221))
  have d : Seq ctx (iff (atom eq 210 222 223) (eq 224 225)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
      let Δ := p::ex 221 p::atom eq 210 222 223::ctx
      have v : Seq Δ p := Seq.top
      have a := single.first.weak.weak.weak.mp v.first
      have b := single.second.weak.weak.weak.mp v.second.first
      have u : Seq Δ (eq 224 221) := eqMove a v.second.second rfl
      exact eqMove b u rfl
    · apply Seq.intro
      apply existsAt 224 _ (by decide +kernel)
      apply existsAt 225 _ (by decide +kernel)
      let Γ := eq 224 225::ctx
      have q : Seq Γ (query 210 222 224) := Seq.top.weak.weak
      have w : Seq Γ (query 210 223 225) := Seq.top.weak
      exact Seq.pair q (Seq.pair w Seq.top)
  exact d.intro.intro.intro.proof

def contains : Tree (test mem) := by
  let p := conj (query 210 222 220) (conj (query 210 223 221) (mem 220 221))
  have d : Seq ctx (iff (atom mem 210 222 223) (mem 224 225)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
      let Δ := p::ex 221 p::atom mem 210 222 223::ctx
      have v : Seq Δ p := Seq.top
      have a := single.first.weak.weak.weak.mp v.first
      have b := single.second.weak.weak.weak.mp v.second.first
      have u : Seq Δ (mem 224 221) := eqMove a v.second.second rfl
      exact eqMove b u rfl
    · apply Seq.intro
      apply existsAt 224 _ (by decide +kernel)
      apply existsAt 225 _ (by decide +kernel)
      let Γ := mem 224 225::ctx
      have q : Seq Γ (query 210 222 224) := Seq.top.weak.weak
      have w : Seq Γ (query 210 223 225) := Seq.top.weak
      exact Seq.pair q (Seq.pair w Seq.top)
  exact d.intro.intro.intro.proof

end LTF.UG2.TupleAtom

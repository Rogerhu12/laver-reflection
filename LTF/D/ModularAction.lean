import LTF.D.ValueZeros
import LTF.D.ProjectedPair

/-! The graph of a row respects divisibility at every positive
quotient level. Inputs and entries are terms in one PA context. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry raiseDvd residue raiseResidue)
open LTF.D.Internal.Projection (environment link ground shiftGround shiftLink)
variable {n : Nat} {Γ : Context n} {s M N a x u v z w y r i j : Term n}

structure Inputs (Γ : Context n) (s M a x u v z w : Term n) : Prop where
  row : Proof Γ (.lt a (two s))
  left : Proof Γ (.lt u (two s))
  right : Proof Γ (.lt v (two s))
  val : Proof Γ (valueF s x u)
  dvd : Proof Γ (dividesF (two x) v)
  first : Proof Γ (C (two s) M a u z)
  second : Proof Γ (C (two s) M a v w)

theorem Inputs.under (p : Inputs Γ s M a x u v z w) (b : Form (n+1)) :
    Inputs (b :: raiseCtx Γ) s.lift M.lift a.lift x.lift u.lift v.lift z.lift w.lift := by
  have k := shiftProof p.val
  rw [liftValue] at k
  exact ⟨(shiftLess p.row).more b, (shiftLess p.left).more b,
    (shiftLess p.right).more b, k.more b, (raiseDvd p.dvd).more b,
    (raiseEntry p.first).more b, (raiseEntry p.second).more b⟩

theorem Inputs.more (p : Inputs Γ s M a x u v z w) (b : Form n) :
    Inputs (b :: Γ) s M a x u v z w :=
  ⟨p.row.more b, p.left.more b, p.right.more b, p.val.more b, p.dvd.more b,
    p.first.more b, p.second.more b⟩

theorem carryLinked (p : Inputs Γ s M a x u v z w)
    (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (h : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨r,a⟩))
    (l : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨i,u⟩))
    (k : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨j,v⟩))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  have e := Projection.nullCell g h l p.first d
  have f : Proof Γ (Step.active (two (Laver.Arith.next y)) N r) :=
    .pair g.fst (.pair g.snd.snd.fst h.fst)
  have t := Step.changeZero f g.snd.snd.snd.snd p.val p.dvd l.fst k.fst
    l.snd.snd k.snd.snd e
  exact Projection.multipleOfZero
    (Projection.project (a := ⟨r,a⟩) (b := ⟨j,v⟩) g h k t p.second)

def remAt (y u : Term n) : Form (n+1) :=
  let d := two (Laver.Arith.next y.lift)
  .and (.lt (var 0) d) (residue d u.lift (var 0))

theorem carryAtColumn (p : Inputs Γ s M a x u v z w)
    (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (h : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨r,a⟩))
    (l : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨i,u⟩))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  let b := remAt y v
  apply Proof.exE (p := b) (representative (powPos (Laver.Arith.next y)) v)
  rw [divLift]
  have m := Proof.here b (raiseCtx Γ)
  exact carryLinked (y := y.lift) (N := N.lift) (r := r.lift) (i := i.lift) (j := var 0)
    (p.under b) ((shiftGround g).more b) ((shiftLink h).more b) ((shiftLink l).more b)
    (.pair m.fst (.pair ((shiftLess p.right).more b) m.snd)) ((raiseDvd d).more b)

theorem carryAtRow (p : Inputs Γ s M a x u v z w)
    (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (h : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨r,a⟩))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  let b := remAt y u
  apply Proof.exE (p := b) (representative (powPos (Laver.Arith.next y)) u)
  rw [divLift]
  have m := Proof.here b (raiseCtx Γ)
  exact carryAtColumn (y := y.lift) (N := N.lift) (r := r.lift) (i := var 0)
    (p.under b) ((shiftGround g).more b) ((shiftLink h).more b)
    (.pair m.fst (.pair ((shiftLess p.left).more b) m.snd)) ((raiseDvd d).more b)

theorem carryAtLevel (p : Inputs Γ s M a x u v z w)
    (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  let b := remAt y a
  apply Proof.exE (p := b) (representative (powPos (Laver.Arith.next y)) a)
  rw [divLift]
  have m := Proof.here b (raiseCtx Γ)
  exact carryAtRow (y := y.lift) (N := N.lift) (r := var 0)
    (p.under b) ((shiftGround g).more b)
    (.pair m.fst (.pair ((shiftLess p.row).more b) m.snd)) ((raiseDvd d).more b)

theorem carryPower (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x u v z w) (b : Proof Γ (.lt y s))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  let l := tableOK (Laver.Arith.next y.lift) (var 0)
  apply Proof.exE (p := l) (levelAt levels y)
  rw [divLift]
  have g := atLevels ((shiftLess b).more l) ((Path.raiseOK f).more l) (Proof.here l _)
  exact carryAtLevel (p.under l) g ((raiseDvd d).more l)

end LTF.D.Internal.Exact

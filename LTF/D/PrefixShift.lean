import LTF.D.RhoPower

/-! Precomposition by a row fixing the entire prefix preserves
its transport. The two rows may act differently above the cut. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (transport shiftColumn)
open LTF.D.Internal.Step (composition)

variable {n : Nat} {Γ : Context n} {K s M B V i j x a b c : Term n}

structure Precompose (Γ : Context n) (K s M B a b c : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  comp : Proof Γ (composition (two s) M a b c)

theorem Precompose.up (d : Precompose Γ K s M B a b c) :
    Precompose (raiseCtx Γ) K.lift s.lift M.lift B.lift a.lift b.lift c.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col,
    shiftLess d.ha, shiftLess d.hb, raiseComposition d.comp⟩

theorem Precompose.more (d : Precompose Γ K s M B a b c) (p : Form n) :
    Precompose (p :: Γ) K s M B a b c :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.ha.more p, d.hb.more p, d.comp.more p⟩

theorem Precompose.keepHit (d : Precompose Γ K s M B a b c)
    (r : Proof Γ (readF s B i x)) (f : Proof Γ (fixesF s M b x))
    (h : Proof Γ (.lt i (Laver.Arith.next K))) (l : Proof Γ (.lt j i))
    (v : Proof Γ (hitF s M a B V j)) : Proof Γ (hitF s M c B V j) := by
  let q := Form.and (readF s.lift.lift B.lift.lift j.lift.lift (var 1))
    (.and (readF s.lift.lift V.lift.lift j.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let p := Form.ex q
  apply Proof.exE (p := p) v
  rw [hitLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hitLift]
  have g := ((d.up.more p).up.more q)
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have m := columnStrict g.col ((shiftLess ((shiftLess l).more p)).more q)
    ((shiftLess ((shiftLess h).more p)).more q) k.fst ((shiftRead ((shiftRead r).more p)).more q)
  have u := fixedRead ((raiseFixes ((raiseFixes f).more p)).more q) m
  exact putHit k.fst k.snd.fst (composeAction g.levels g.table g.ha g.hb g.comp u k.snd.snd)

theorem Precompose.keepPrefix (d : Precompose Γ K s M B a b c)
    (r : Proof Γ (readF s B (Laver.Arith.next i) x)) (f : Proof Γ (fixesF s M b x))
    (h : Proof Γ (.lt i K)) (v : Proof Γ (transport i s M a B V)) :
    Proof Γ (transport i s M c B V) := by
  let p := Form.lt (var 0) (Laver.Arith.next i.lift)
  have t := (bothSucc i K).closed.mp h
  exact .gen (.intro ((d.up.more p).keepHit ((shiftRead r).more p)
    ((raiseFixes f).more p) ((shiftLess t).more p) (Proof.here p _)
    ((v.fresh.more p).mp (Proof.here p _))))

theorem extendTransport
    (v : Proof Γ (below i (hitF s.lift M.lift a.lift B.lift V.lift (var 0))))
    (h : Proof Γ (hitF s M a B V i)) : Proof Γ (transport i s M a B V) := by
  apply Path.nextBelow i _ v
  simp only [Form.inst, Coordinates.hitSub, Term.sub, unplug]
  exact h

end LTF.D.Internal.Exact

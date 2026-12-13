import LTF.D.OrbitPowers

/-! If a shifts the origin orbit by j, then the table entry a*1
acts as a one-step shift on the suffix starting at j. Both uses of
a are made at indices with targets in the certified orbit. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Step (C raiseEntry tailLess)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Path (walk crossing destination transitionAt)
open LTF.D.Internal.Coordinates (reindex actionLift)

variable {n : Nat} {Γ : Context n} {s M B K j i u a r x y z w : Term n}

structure RhoData (Γ : Context n) (K s M B j a r : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  run : Proof Γ (walk s B s M K)
  row : Proof Γ (.lt a (two s))
  move : Proof Γ (shifts K s M B (num 0) j a)
  entry : Proof Γ (C (two s) M a (num 1) r)

theorem RhoData.up (d : RhoData Γ K s M B j a r) :
    RhoData (raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift a.lift r.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, raiseRun d.run, shiftLess d.row,
    raiseShifts d.move, raiseEntry d.entry⟩

theorem RhoData.more (d : RhoData Γ K s M B j a r) (p : Form n) :
    RhoData (p :: Γ) K s M B j a r :=
  ⟨d.levels.more p, d.table.more p, d.run.more p, d.row.more p, d.move.more p,
    d.entry.more p⟩

private theorem raiseRhoInput (h : Proof Γ (runInput K s B j (num 1) i x y)) :
    Proof (raiseCtx Γ) (runInput K.lift s.lift B.lift j.lift (num 1) i.lift x.lift y.lift) := by
  have k := shiftProof h
  simp only [Form.lift, runInputSub, Term.sub, shiftEq] at k
  exact k

theorem RhoData.square (d : RhoData Γ K s M B j a r)
    (h : Proof Γ (runInput K s B j (num 1) i x y))
    (e : Proof Γ (.eq i (add j u))) (c : Proof Γ (crossing s B s M u z w)) :
    Proof Γ (actionF s M r x y) := by
  have m := tr (addSwap u j) (sym e)
  have t := tr (succAdd u j) (addR (num 1) m)
  have hi := (cancelSuccLt i K).closed.mp h.snd.fst
  have l := shiftAt d.move (notLtZero u)
    (leftLt m (ltTrans hi (selfNext K))) c.fst (reindex h.snd.snd.fst (sym m))
  have v := shiftAt d.move (notLtZero (Laver.Arith.next u))
    (leftLt t h.snd.fst) c.snd.fst (reindex h.snd.snd.snd (sym t))
  exact intertwine d.levels d.table d.row d.table.snd.fst d.entry l c.snd.snd v

theorem RhoData.atGap (d : RhoData Γ K s M B j a r)
    (h : Proof Γ (runInput K s B j (num 1) i x y))
    (e : Proof Γ (.eq i (add j u))) : Proof Γ (actionF s M r x y) := by
  have hi := (cancelSuccLt i K).closed.mp h.snd.fst
  have hu := tailLess (leftLt (sym e) hi)
  let p := destination s.lift B.lift s.lift M.lift u.lift (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift u.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (transitionAt d.run hu)
  rw [actionLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [actionLift]
  exact ((d.up.more p).up.more q).square (u := u.lift.lift) (z := var 1) (w := var 0)
    ((raiseRhoInput ((raiseRhoInput h).more p)).more q)
    ((shiftEqual ((shiftEqual e).more p)).more q) (Proof.here q _)

theorem RhoData.atIndex (d : RhoData Γ K s M B j a r)
    (h : Proof Γ (runInput K s B j (num 1) i x y)) : Proof Γ (actionF s M r x y) := by
  let p := Form.eq i.lift (add j.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot j i).closed.mp h.fst)
  rw [actionLift]
  exact (d.up.more p).atGap (u := var 0) ((raiseRhoInput h).more p) (.here p _)

theorem RhoData.suffix (d : RhoData Γ K s M B j a r) :
    Proof Γ (shifts K s M B j (num 1) r) := by
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift j.lift.lift.lift
    (num 1) (var 2) (var 1) (var 0)
  exact .gen (.gen (.gen (.intro ((d.up.up.up.more p).atIndex (.here p _)))))

theorem RhoData.fixed (d : RhoData Γ K s M B j a r)
    (b : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) :
    Proof Γ (fixesF s M r x) := by
  have e := zeroPlus (Γ := Γ) j
  have u := shiftAt d.move (notLtZero (num 0)) (leftLt e b) d.run.fst
    (reindex v (sym e))
  exact fixLift d.levels d.table d.row d.table.snd.fst
    (productBound d.table d.row d.table.snd.fst d.entry) d.entry u (Path.noHops _)

end LTF.D.Internal.Exact

import LTF.D.FourRow

/-! The two sources are C₁,C₂ and C₅,C₆. All four codes and T
come from the same orbit. In particular C₂ precedes C₅ strictly. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Path (height)
open LTF.D.Internal.Coordinates (blockTest)

variable {n : Nat} {Γ : Context n} {k K H s M B J L U R V T P X : Term n}

structure Bands (Γ : Context n) (H s B L U R V : Term n) : Prop where
  first : Proof Γ (rung H s B (num 0) L)
  second : Proof Γ (rung H s B (tick 1 (num 0)) U)
  fifth : Proof Γ (rung H s B (tick 4 (num 0)) R)
  sixth : Proof Γ (rung H s B (tick 5 (num 0)) V)

theorem Bands.under (b : Bands Γ H s B L U R V) (p : Form (n+1)) :
    Bands (p :: raiseCtx Γ) H.lift s.lift B.lift L.lift U.lift R.lift V.lift :=
  ⟨(raiseRung b.first).more p, (raiseRung b.second).more p, (raiseRung b.fifth).more p,
    (raiseRung b.sixth).more p⟩

theorem LadderData.verify (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (b : Bands Γ (height k) s B L U R V)
    (p : Proof Γ (fourRow K (height k) s M B L P))
    (t : Proof Γ (targets (Laver.Arith.next k) (height k) s B X))
    (a : Proof Γ (targetRead (height k) s B X (num 0) T)) :
    Proof Γ (blockTest k s M B X T P L U R V) := by
  have trk := d.track p.snd.snd r t a
  have h := initialRoom r
  have h5 := coveredDrop (j := tick 5 (num 0)) 3 h
  have h4 := coveredPrev (j := tick 4 (num 0)) h5
  have h1 := coveredDrop (j := tick 1 (num 0)) 3 h4
  have w := rungChange targetZero a.snd.fst
  have lu := useLaw (d.adjacent (num 0)) h1 b.first b.second
  have rv := useLaw (d.adjacent (tick 4 (num 0))) h5 b.fifth b.sixth
  have ur := d.span (j := tick 1 (num 0)) 2 h4 b.second b.fifth
  have vt := d.span (j := tick 5 (num 0)) 2 h b.sixth w
  have ut := d.combineLinks ur (d.combineLinks rv vt)
  have pr := fourTransport (j := num 0) p.snd.snd h4 b.first b.fifth
  have pv := fourTransport (j := tick 1 (num 0)) p.snd.snd h5 b.second b.sixth
  refine .pair trk (.pair ?_ (.pair ?_ (.pair lu.fst.snd (.pair ur.snd.snd
    (.pair p.fst (.pair p.snd.fst (.pair pr pv)))))))
  · exact .pair lu.fst.fst (.pair lu.snd.fst.fst (.pair lu.snd.snd ut.snd.snd))
  · exact .pair rv.fst.fst (.pair rv.snd.fst.fst (.pair rv.snd.snd vt.snd.snd))

end LTF.D.Internal.Exact

/- Adapted for the G14 column construction from LTF/UG3/FourAtom.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FourCode

namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private def indexed (a b : Nat) := conj (mem a 6) (mem b 6)
private def marked (a b x y : Nat) := conj (query 10 a x) (query 10 b y)
private def readAt (a b x y : Nat) := imp (indexed a b)
  (imp (Coordinate.total 10 6) (imp (marked a b x y)
    (iff (reads 10 a b) (mem x y))))

private def lookupAt : Tree (all 60 (all 61 (all 62 (all 63 (readAt 60 61 62 63))))) := by
  have s : Seq [] (all 51 (all 52 (readAt 20 21 51 52))) :=
    (Seq.mp.liftTree Coordinate.read).inst 10 (by decide)
  have d : Seq [] (all 20 (all 21 (all 51 (all 52 (readAt 20 21 51 52))))) :=
    ⟨.generalize 20 (.generalize 21 s.proof)⟩
  have t : Seq [] (all 60 (all 61 (all 62 (all 63 (readAt 60 61 62 63))))) :=
    alpha d (by decide)
  exact t.proof

private def readPair {i j : Nat} (hi : Name i) (hj : Name j) :
    Tree (readAt (slot i) (slot j) i j) := by
  have t : Seq [] (all 60 (all 61 (all 62 (all 63 (readAt 60 61 62 63))))) := ⟨lookupAt⟩
  have d : Seq [] (readAt (slot i) (slot j) i j) := by
    cases (slotCase i hi) <;> cases (slotCase j hj)
    · exact (((t.inst 20 (by decide)).inst 20 (by decide)).inst 31 (by decide)).inst 31 (by decide)
    · exact (((t.inst 20 (by decide)).inst 21 (by decide)).inst 31 (by decide)).inst 32 (by decide)
    · exact (((t.inst 20 (by decide)).inst 23 (by decide)).inst 31 (by decide)).inst 33 (by decide)
    · exact (((t.inst 20 (by decide)).inst 24 (by decide)).inst 31 (by decide)).inst 34 (by decide)
    · exact (((t.inst 21 (by decide)).inst 20 (by decide)).inst 32 (by decide)).inst 31 (by decide)
    · exact (((t.inst 21 (by decide)).inst 21 (by decide)).inst 32 (by decide)).inst 32 (by decide)
    · exact (((t.inst 21 (by decide)).inst 23 (by decide)).inst 32 (by decide)).inst 33 (by decide)
    · exact (((t.inst 21 (by decide)).inst 24 (by decide)).inst 32 (by decide)).inst 34 (by decide)
    · exact (((t.inst 23 (by decide)).inst 20 (by decide)).inst 33 (by decide)).inst 31 (by decide)
    · exact (((t.inst 23 (by decide)).inst 21 (by decide)).inst 33 (by decide)).inst 32 (by decide)
    · exact (((t.inst 23 (by decide)).inst 23 (by decide)).inst 33 (by decide)).inst 33 (by decide)
    · exact (((t.inst 23 (by decide)).inst 24 (by decide)).inst 33 (by decide)).inst 34 (by decide)
    · exact (((t.inst 24 (by decide)).inst 20 (by decide)).inst 34 (by decide)).inst 31 (by decide)
    · exact (((t.inst 24 (by decide)).inst 21 (by decide)).inst 34 (by decide)).inst 32 (by decide)
    · exact (((t.inst 24 (by decide)).inst 23 (by decide)).inst 34 (by decide)).inst 33 (by decide)
    · exact (((t.inst 24 (by decide)).inst 24 (by decide)).inst 34 (by decide)).inst 34 (by decide)
  exact d.proof

private def matchAt (v r a b : Nat) := all 10 (imp (maps 10 6 v)
  (iff (query r 52 10) (reads 10 a b)))
private def atomLaw (a b : Nat) := conj (mem 52 7)
  (conj (matchAt 3 8 a b) (matchAt 4 9 a b))

private def oneSide (v r : Nat) (ok : clear (conj (truth v r) (need 1 6 6)) = true) :
    Rule (conj (truth v r) (need 1 6 6)) (matchAt v r 50 51) := by
  let a := conj (truth v r) (need 1 6 6)
  have d : Seq [a] a := Seq.top
  have w := (d.first.spec.weak.mp (Seq.top (p := maps 10 6 v))).first.spec.spec.spec.mp d.second.weak
  have e : a.occurs 10 = false := by
    unfold clear at ok
    simpa using List.all_eq_true.mp ok 10 (by decide)
  exact (Seq.gen 10 w.intro (by simp [Fresh,e])).intro.proof

private def forms : Tree (all 50 (all 51 (imp system
    (imp (indexed 50 51) (ex 52 (atomLaw 50 51)))))) := by
  let Γ := [indexed 50 51,system]
  have h : Seq Γ system := Seq.top.weak
  have e : Seq Γ (indexed 50 51) := Seq.top
  have d : Seq Γ (ex 52 (atomLaw 50 51)) := by
    apply Seq.obtainEx (Seq.mp.liftTree (tagExists 1)) _ (fresh (by decide)) (by decide)
    have w : Seq (tag 1 52 50 51::Γ) (need 1 6 6) :=
      Seq.pair e.first.weak (Seq.pair e.second.weak Seq.top)
    have x := h.first.first.first.spec.spec.spec.weak.mp w
    have y := (Seq.mp.liftTree (oneSide 3 8 (by decide))).mp (Seq.pair h.second.first.weak w)
    have z := (Seq.mp.liftTree (oneSide 4 9 (by decide))).mp (Seq.pair h.second.second.weak w)
    exact Seq.witness 52 (Seq.pair x (Seq.pair y z))
  exact .generalize 50 (.generalize 51 d.intro.intro.proof)

private def cells {i j : Nat} (hi : Name i) (hj : Name j) :
    Rule system (imp (indexed (slot i) (slot j)) (ex 52 (atomLaw (slot i) (slot j)))) := by
  have h : Seq [] (all 50 (all 51 (imp system
      (imp (indexed 50 51) (ex 52 (atomLaw 50 51)))))) := ⟨forms⟩
  have t : Seq [] (imp system (imp (indexed (slot i) (slot j))
      (ex 52 (atomLaw (slot i) (slot j))))) := by
    cases (slotCase i hi) <;> cases (slotCase j hj)
    · exact (h.inst 20 (by decide)).inst 20 (by decide)
    · exact (h.inst 20 (by decide)).inst 21 (by decide)
    · exact (h.inst 20 (by decide)).inst 23 (by decide)
    · exact (h.inst 20 (by decide)).inst 24 (by decide)
    · exact (h.inst 21 (by decide)).inst 20 (by decide)
    · exact (h.inst 21 (by decide)).inst 21 (by decide)
    · exact (h.inst 21 (by decide)).inst 23 (by decide)
    · exact (h.inst 21 (by decide)).inst 24 (by decide)
    · exact (h.inst 23 (by decide)).inst 20 (by decide)
    · exact (h.inst 23 (by decide)).inst 21 (by decide)
    · exact (h.inst 23 (by decide)).inst 23 (by decide)
    · exact (h.inst 23 (by decide)).inst 24 (by decide)
    · exact (h.inst 24 (by decide)).inst 20 (by decide)
    · exact (h.inst 24 (by decide)).inst 21 (by decide)
    · exact (h.inst 24 (by decide)).inst 23 (by decide)
    · exact (h.inst 24 (by decide)).inst 24 (by decide)
  exact t.proof

private def premise (v r i j : Nat) := conj Four.axes (matchAt v r (slot i) (slot j))
private def evaluates (v r : Nat) {i j : Nat} (hi : Name i) (hj : Name j)
    (ok : clear (premise v r i j) = true) :
    Rule (premise v r i j) (evalAt v r 52 (mem i j)) := by
  let a := premise v r i j
  let Γ := [env v 10,a]
  have h : Seq Γ a := Seq.top.weak
  have e : Seq Γ (env v 10) := Seq.top
  have x := Seq.pair ((Seq.mp.liftTree (getSlot hi)).mp h.first)
    ((Seq.mp.liftTree (getSlot hj)).mp h.first)
  have y := Seq.pair ((Seq.mp.liftTree (getValue 10 hi)).mp e.second)
    ((Seq.mp.liftTree (getValue 10 hj)).mp e.second)
  have z := (((Seq.mp.liftTree (readPair hi hj)).mp x).mp e.first.first.second).mp y
  exact (close (chain (h.second.spec.mp e.first) z).intro ok).intro.proof

def atom (i j : Nat) (hi : Name i) (hj : Name j) : Proves (mem i j) (mem i j) := by
  have f : Seq [frame] frame := Seq.top
  have x := Seq.pair ((Seq.mp.liftTree (getSlot hi)).mp f.first)
    ((Seq.mp.liftTree (getSlot hj)).mp f.first)
  have y := ((Seq.mp.liftTree (cells hi hj)).mp f.second).mp x
  have t : Seq [frame] (coded (mem i j) (mem i j)) := by
    apply Seq.obtainEx y _ (fresh (by decide)) (by simp [coded,ex,occurs])
    let Γ := [atomLaw (slot i) (slot j),frame]
    have k : Seq Γ (atomLaw (slot i) (slot j)) := Seq.top
    have a := (Seq.mp.liftTree (evaluates 3 8 hi hj
      (by cases (slotCase i hi) <;> cases (slotCase j hj) <;> decide))).mp
      (Seq.pair f.first.weak k.second.first)
    have b := (Seq.mp.liftTree (evaluates 4 9 hi hj
      (by cases (slotCase i hi) <;> cases (slotCase j hj) <;> decide))).mp
      (Seq.pair f.first.weak k.second.second)
    exact Seq.witness 52 (Seq.pair k.first (Seq.pair a b))
  exact t.intro.proof

end LTF.UG2.Column.Three

import LTF.TOP3.NameSuccessor
import LTF.TOP3.CommandDelay

/-! Refuting empty and successor graphs in the column semantics.
A nonempty name already has a member. Distinguishing a purported
successor needs at most two stages, one for the missing numeral
and one for a distinguishing member. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem nonemptyNo (hc : lt (quant k (opposite (holds k i))) d) (ne : i ≠ k)
    (a : Load w i x) (bad : x ≠ beta (num 0))
    (e : (frame L p d).Step (num 2) w z) :
    (signs L p v hd (quant k (opposite (holds k i)))).neg z := by
  have ne' : ∃ y, mem y x := by
    apply Classical.byContradiction
    intro none
    exact bad (H6.Names.extensional a.ok.2.real (H6.Names.finite_dom _ _) fun y =>
      iff_of_false (fun h => none ⟨y,h⟩) (H6.Names.zeroEmpty _))
  obtain ⟨y,t,m,_⟩ := foundation a.ok.2 ne'
  obtain ⟨u,j,b⟩ := install (y := y) w (varLow hc) ⟨w.front.bound (zero_le _),t⟩
  rw [numeral 1] at e
  apply f.allNoAt hc e j
  intro q step
  exact f.double (subLow hc) step (memYes g hd (insideNeg (subLow hc)) b (a.alt j ne) m)

theorem differentBody (hc : lt (succTest i j k) d)
    (a : Load w i (beta n)) (b : Load w j y) (t : Load w k x)
    (bad : ¬ (mem x y ↔ mem x (beta (S n))))
    (e : (frame L p d).Step (num 5) w z) :
    (signs L p v hd (succTest i j k)).neg z := by
  obtain ⟨q,early,late⟩ := Frame.parts (i := 2) (j := 3) e
  have m := (iffLow hc).1
  have l := (disjLow (iffLow hc).2).1
  have r := (disjLow (iffLow hc).2).2
  apply f.iffNo hc late
  by_cases h : mem x y
  · have miss : ¬ (mem x (beta n) ∨ x = beta n) :=
      fun hit => bad (iff_of_true h ((H6.History.successor n x).mpr hit))
    exact .inl ⟨memYes g hd m (t.stable early) (b.stable early) h,
      f.orNo (iffLow hc).2 early (memNo g hd l t a (fun v => miss (.inl v)))
        (eqNo g hd r t a (fun v => miss (.inr v)))⟩
  have ok : mem x (beta (S n)) := Classical.byContradiction
    (fun miss => bad (iff_of_false h miss))
  exact .inr ⟨f.orYes (iffLow hc).2 early
    (((H6.History.successor n x).mp ok).imp (memYes g hd l t a) (eqYes g hd r t a)),
    memNo g hd m (t.stable early) (b.stable early) h⟩

theorem differentSucc (hc : lt (quant k (succTest i j k)) d) (ik : i ≠ k) (jk : j ≠ k)
    (a : Load w i (beta n)) (b : Load w j y) (bad : y ≠ beta (S n))
    (e : (frame L p d).Step (num 8) w z) :
    (signs L p v hd (quant k (succTest i j k))).neg z := by
  obtain ⟨q,l,suf⟩ := Frame.parts (i := 1) (j := 7) e
  obtain ⟨u,m,h⟩ := Frame.parts (i := 1) (j := 6) suf
  have val := (betaNext a.ok.2).1.mono (later l) (later l)
  have wit : ∃ x, Depth (u.col (num 0)) (u.col (num 0)) x ∧
      ¬ (mem x y ↔ mem x (beta (S n))) := by
    apply Classical.byContradiction
    intro none
    apply bad
    apply Names.ext (b.stable l).ok.2 val
    intro x v
    exact Classical.byContradiction fun no => none ⟨x,v.mono (later m) (later m),no⟩
  obtain ⟨x,r,miss⟩ := wit
  obtain ⟨v,edit,t⟩ := install (y := x) u (varLow hc) ⟨u.front.bound (zero_le _),r⟩
  rw [numeral 5] at h
  exact f.allNoAt hc h edit fun s => differentBody g hd f (subLow hc)
    (((a.stable l).stable m).alt edit ik) (((b.stable l).stable m).alt edit jk) t miss s

#print axioms nonemptyNo
#print axioms differentSucc
end LTF.TOP3.Command.Names

import LTF.TOP3.SyntaxTransfer
import LTF.TOP3.SyntaxPolarity
import LTF.TOP3.RelativeTrace

/-! Reuse a price on the very same chain and at the same times. A
different tuple is installed only on the side where the earlier
judgement is available. No well-formedness premise is needed. -/
namespace LTF.TOP3.Command.Env.Binary
open LTF.A.Model LTF.I.References
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b n v a u m X z t₁ t₂ : M}
  {T : Table s t} {P : Slots T h M} {p : Finite P b} {raw : M → M → M → Prop}
  {c : Chain T h H l X}

theorem reuseAt
    (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
    (hd : lt d H) (size : lt a (Syntax.tower (S m))) (f : lt a d) (k : lt u d)
    (ca : Syntax.Records m a z) (cu : Syntax.Records m u z)
    (yes : Command.Valid (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) n a) :
    Command.Valid (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) n u := by
  let R := Syntax.Matching m a u
  have r : Definable₂ R := Syntax.matchingDef m a u
  have inj : PartialBijection R := fun h k => Syntax.bijective ca cu h k
  have rel := transfer g hd r inj size f k (Syntax.aligned ca cu)
  have neg := Relates.negative g hd (coupledMove p d R) f k rel
  intro w x step bad
  change Point.Step n w x at step
  obtain ⟨e,valid,sync⟩ := couple r inj (show Env.Good P d b (w.col (num 0)) w.arg from w.valid)
  have tr := Relative.Trace.ofStep step
  have live : (slots p d).ok (x.col (num 0)) e := tr.keep (P := slots p d) (x := e) valid
  let y : Point c.series (slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,valid⟩
  let z' : Point c.series (slots p d) := ⟨x.col,x.time,e,x.bound,x.src,x.front,live⟩
  have path : Point.Step n y z' := ⟨step.1,rfl,step.2.2⟩
  refine yes path ⟨trivial,?_⟩
  obtain ⟨j,row,src⟩ := w.src
  have h := succ_le_of_lt (affordable hd f)
  have right := (g.negative hd k w row src).mp bad.2
  apply (g.negative hd f y row src).mpr
  exact (neg _ _ _ _ (y.active h row src) (w.active h row src) sync).mpr right

theorem reuse
    (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
    (hd : lt d H) (hit : Segment d t₁) (ok : Checked t₁ a)
    (hit' : Segment d t₂) (ok' : Checked t₂ u)
    (ca : Syntax.Records (add (Syntax.peak d) (Syntax.peak d)) a z)
    (cu : Syntax.Records (add (Syntax.peak d) (Syntax.peak d)) u z)
    (yes : Command.Valid (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) n a) :
    Command.Valid (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) n u := by
  intro w x step bad
  exact reuseAt g hd (Syntax.segmentCode (Syntax.peakBound d) hit ok).1
    (lt_of_lt_of_le (Wire.checkedLow ok) (Wire.segmentLe hit))
    (lt_of_lt_of_le (Wire.checkedLow ok') (Wire.segmentLe hit')) ca cu yes step bad

#print axioms reuseAt
#print axioms reuse
end LTF.TOP3.Command.Env.Binary

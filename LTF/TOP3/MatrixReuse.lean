import LTF.TOP3.MatrixAligned
import LTF.TOP3.MatrixRun
import LTF.TOP3.RelativeTrace

/-! A checked occurrence pays the same price on all occurrences
of its profile. Only its assignment is changed. Both endpoints of
the original stack interval and all their guards are retained. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open LTF.I.References
open Syntax (Records peak)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {t₁ t₂ : M}

theorem Twin.shown (r : Twin L P K R i F U V) (lim : le (add R i) H)
    {w z : StateAt L P K j} (time : w.1.time = z.1.time) (col : w.1.col = z.1.col)
    (age : w.2.val = z.2.val) (same : F w.1.arg z.1.arg) :
    Shown i U w ↔ Shown i V z := by
  constructor
  · rintro ⟨x,q,t,ht,f,s⟩
    have g : z.1.col = image T t (L.col z.1.time) := by rw [← time,← col,f]
    have live := q.live w.2.property
    have a := z.1.active lim ht g
    rw [← time] at a
    refine ⟨x,by rw [← age]; exact q,t,ht,g,?_⟩
    rw [← time]
    exact (r x live _ _ _ _ (w.1.active lim ht f) a same).mp s
  rintro ⟨x,q,t,ht,f,s⟩
  have g : w.1.col = image T t (L.col w.1.time) := by rw [time,col,f]
  have live := q.live z.2.property
  have a := w.1.active lim ht g
  rw [time] at a
  refine ⟨x,by rw [age]; exact q,t,ht,g,?_⟩
  rw [time]
  exact (r x live _ _ _ _ a (z.1.active lim ht f) same).mpr s

def Cost (L : Series T h H l) (p : Env.Finite P b) (K j d B v n a : M) :=
  ∀ w z : StateAt L (Env.slots p d) K j,
    (Space L (Env.slots p d) K j).Step n w z → Shown (Rank.no a) (minus B v a) w → False

theorem reuse (c : Chain T h H l X) (p : Env.Finite P b)
    (lines : Lines c.series (Env.edit p d) (atomAt c.series raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H)
    (hit : Segment d t₁) (ok : Checked t₁ a) (hit' : Segment d t₂) (ok' : Checked t₂ u)
    (ca : Records (add (peak d) (peak d)) a k) (cu : Records (add (peak d) (peak d)) u k)
    (yes : Cost c.series p K j d B v n a) : Cost c.series p K j d B v n u := by
  let F := Syntax.Matching (add (peak d) (peak d)) a u
  have f : Definable₂ F := Syntax.matchingDef _ _ _
  have inj : Env.PartialBijection F := fun h k => Syntax.bijective ca cu h k
  have left := lt_of_lt_of_le (Wire.checkedLow ok) (Wire.segmentLe hit)
  have right := lt_of_lt_of_le (Wire.checkedLow ok') (Wire.segmentLe hit')
  have rel := corresponding (C := c) lines hi f inj
    (Syntax.segmentCode (Syntax.peakBound d) hit ok).1 left right (Syntax.aligned ca cu)
  intro w z step bad
  obtain ⟨e,g,sync⟩ := Env.couple f inj
    (show Env.Good P d b (w.1.col (num 0)) w.1.arg from w.1.valid)
  have base : Point.Step n w.1 z.1 := step.1
  have live : (Env.slots p d).ok (z.1.col (num 0)) e :=
    (Relative.Trace.ofStep base).keep (P := Env.slots p d) (x := e) g
  let x : Point c.series (Env.slots p d) := ⟨w.1.col,w.1.time,e,w.1.bound,w.1.src,w.1.front,g⟩
  let y : Point c.series (Env.slots p d) := ⟨z.1.col,z.1.time,e,z.1.bound,z.1.src,z.1.front,live⟩
  have path : Point.Step n x y := ⟨base.1,rfl,base.2.2⟩
  apply yes (x,w.2) (y,z.2) ⟨path,step.2⟩
  rw [← rel.1.2] at bad
  exact (rel.2.2.shown (wideOf hi left).2 (w := (x,w.2)) (z := w) rfl rfl rfl sync).mpr bad

#print axioms Twin.shown
#print axioms reuse
end LTF.TOP3.Command.Age.Matrix

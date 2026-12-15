import LTF.TOPJOIN.Wire
import LTF.TOPJOIN.Segments

/-! Form the forward witness on exactly the same trial that
decided membership of the proposed input. Advancing three times
carries its equivalence to the stored image of the old input. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}
variable {a₀ a₁ a₂ i₀ i₁ i₂ : M}

theorem recordBound (a : Seed R w) :
    le (T.action w.src (S (floorAt L D 15))) (w.point.col (num 0)) :=
  le_trans (T.act_mono R.recordLevel) (releaseAt w a.1)

theorem recordLive (a : Seed R w) :
    lt (T.action w.src (floorAt L D 15)) s :=
  lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self _)))
    (lt_of_le_of_lt (recordBound a) (w.point.front.bound (zero_le _)))

theorem bundleBound (a : Seed R w) :
    le (T.action w.src (floorAt L D 13)) (w.point.col (num 0)) :=
  le_trans (T.act_mono R.margin.bundle)
    (le_trans (T.act_mono (le_of_lt (lt_succ_self _))) (recordBound a))

theorem storeBundle (a : Seed R w) (path : Pinned.Step (num 3) w o) (sx : SlotAt w i x)
    (hit : presentIn p raw (w.point.col (num 0)) x (P.push w.src R.left)) :
    ∃ y a₀ a₁ a₂, Bundle g p f o.src (o.point.col (num 0)) x y a₀ a₁ a₂
      (P.push o.src R.left) (P.push o.src R.record) := by
  obtain ⟨x₀,h₀,e⟩ := (a.lowerCut.inside a.2.2.2.1).mp hit
  obtain ⟨z,payload,b,c,l,r,last⟩ := Graph.covers g p R.margin w.row (recordLive a) h₀
  have top := o.point.front.bound (zero_le _)
  have base := w.point.front.base
  have rise := afterStep path
  have low := le_trans (bundleBound a) rise
  have left := l.raise low top
  have right := r.raise low top
  have pair := last.raise low top
  have shiftEq := Pinned.stepAt R.drive path _ (zero_le _)
  have shiftLim := Pinned.roomAt R.drive path _ (zero_le _)
  have moved := Full.act g (Full.rev g e) (Pinned.rowAt R.drive w) shiftLim
  rw [shiftEq] at moved
  have ok := (sx.later path).ok
  have oky := (slots g p).valid sx.ok (Pinned.rowAt R.drive w) shiftLim
  rw [shiftEq] at oky
  have old := Full.raise g (Full.rev g e) rise top
  have hx := extendMember g (oldOk g a.2.2.2.1.ok) hit rise top
  have hz := (R.saved.fullRead w.row (le_trans (recordBound a) rise) top (x := z)).mpr
    ⟨z,payload,fullSelf g p (oldOk g pair.2.2.1)⟩
  rw [path.2.2]
  refine ⟨P.push (w.advance f) x,z,b,c,Pinned.Image.current R.drive path sx.ok,hx,hz,?_,?_,pair⟩
  · exact relabel left base old old (fullSelf g p (oldOk g left.2.2.1)) ok ok left.2.2.1
  exact relabel right base old moved (fullSelf g p (oldOk g right.2.2.1)) ok oky right.2.2.1

#print axioms storeBundle
end LTF.TOPJOIN

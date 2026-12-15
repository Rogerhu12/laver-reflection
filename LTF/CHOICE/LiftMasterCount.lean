import LTF.CHOICE.LiftMasterData

/-! The successor collapse yields an injection for any ground set
below its target. Projecting the filter twice keeps all three models
over the same checks. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

open Collapse

private theorem injected {Y : Type} {s' : Y → Y → Prop} {U : Base s'}
    {R : LTF.CHOICE.Poset s'} {H : R.Cond → Prop} (C : R.Context H)
    {δ α K L' x : Y} (reg : Regular s' δ) (prod : Product s' δ α K)
    (cols : ColumnValues U δ α L') (p : Presents s' δ K L' R)
    (small : s' (U.rank x) α) :
    ∃ g, Injects C.mem g (C.check U x) (C.check U δ) := by
  have col : Columns C.mem (C.check U δ) (C.check U x) := by
    apply C.collapsedColumn U (A := x) (j := U.rank x) p reg prod small
    intro y my i a mi q
    apply (cols _ small i a mi q y).mpr
    exact (U.powerStage (U.rankOrd x) y).mpr
      ((U.stageClosed (U.rankOrd x)) _ ((U.memStage (U.rankOrd x) _).mpr (U.rankMem my)))
  exact col.injects (C.base U).toSets (C.checkOrdinal U _ reg.limit.1)

variable {F} (data : F.MasterData S)

include limits in
theorem countSuccessor {x δ : X} (ij : Next r i.val j.val)
    (row : F.RowAt i ((F.side i).checkName S δ) k l pool)
    (rise : Rise (F.side i) S ν ((F.side i).checkName S δ) k l pool)
    (ord : Ordinal r δ) (small : r x (S.stage δ))
    {H : (F.side j).Cond → Prop} (J : (F.side j).Context H) :
    ∃ g, Injects J.mem g (J.check S x) (J.check S δ) := by
  have m := (ij i.val).mpr (.inr rfl)
  obtain ⟨_,e⟩ := F.betweenStored limits (a := i) (b := j) m
  let C : (F.side i).Context ((F.between limits (a := i) (b := j) m).project H) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep e⟩
  obtain ⟨z,o⟩ := over e C S J
  obtain ⟨Q,p,U,E,f,h,_,w⟩ := rise.model (row.before limits (b := j) ij m) e C J rfl o.initial o.check
  have t := (stageEntry (C.initial S) S (C.base S) ord x).mp small
  have low := ((C.base S).memStage (C.checkOrdinal S δ ord) _).mp t
  have reg := rise.ready C
  have mx := (C.checkOrdinal S ν rise.safeData.1.1.1).1 _ reg.2 _ low
  have cols := (Syntax.columnsIff (C.base S) (C.checkOrdinal S ν rise.safeData.1.1.1)).mp
    (rise.columns C)
  obtain ⟨g,hg⟩ := injected (U := C.base S) (δ := C.check S δ) (α := C.check S ν)
    (x := C.check S x) E reg.1.1 (rise.keys C) cols p mx
  have inj := injectUp h hg
  rw [w (C.check S x),w (C.check S δ),o.check x,o.check δ] at inj
  exact ⟨_,inj⟩

include data limits in
theorem countBelow (db : r b.val D.direct) (m : r i.val b.val) :
    Counted S (F.side b) (F.side i).base b.val := by
  intro H J
  obtain ⟨j,nj,mj⟩ := data.stepBelow (b := b) (i := i) db m
  obtain ⟨a,na,ma⟩ := data.stepBelow (b := b) (i := j) db mj
  obtain ⟨ν,d,k,l,pool,_,rise,_,low,next⟩ := data.row i
  obtain ⟨ν',k',l',pool',row,rise'⟩ := next j nj
  obtain ⟨_,e⟩ := F.betweenStored limits (a := a) (b := b) ma
  let C : (F.side a).Context ((F.between limits (a := a) (b := b) ma).project H) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep e⟩
  obtain ⟨z,o⟩ := over e C S J
  obtain ⟨g,h⟩ := countSuccessor (i := j) (j := a) (δ := ν) (x := (F.side i).base)
    limits na row rise' rise.safeData.1.1.1 rise.safeData.2 C
  have inj := injectUp o.initial h
  rw [o.check (F.side i).base,o.check ν] at inj
  exact ⟨ν,_,low _ db m,inj⟩

#print axioms countBelow
end LTF.CHOICE.Lift.Iteration.Segment.Frame

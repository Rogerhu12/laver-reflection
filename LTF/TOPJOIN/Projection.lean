import LTF.TOPJOIN.Schedule

/-! Projecting an assignment commutes with pinned steps and moves.
Conversely every such step or move of the projection lifts while
retaining the source of its endpoint. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}

theorem sameSite {src dst : Site L p d} (hp : src.point = dst.point) (hs : src.src = dst.src) :
    src = dst := by
  cases src
  cases dst
  cases hp
  cases hs
  rfl

noncomputable def over (e : M) (w : Site L p d) : Site L p d :=
  ⟨atEnv e w.point,w.src,w.row,w.col⟩

theorem advanceOver (e : M) (g : Pinned.Step n w o) :
    Pinned.Step n (over e w) (over e o) :=
  ⟨g.1,congrArg (project d b e) g.2.1,g.2.2⟩

theorem moveOver (e : M) (g : Pinned.Move w o) :
    Pinned.Move (over e w) (over e o) := by
  obtain ⟨j,r,c,t,a⟩ := g
  refine ⟨j,r,c,t,?_⟩
  change project d b e o.point.arg = Env.act p d j (project d b e w.point.arg)
  rw [a]
  exact projectPush p d e _ j

theorem fromAdvance (g : Pinned.Step n (over e w) o) :
    ∃ y, Pinned.Step n w y ∧ over e y = o := by
  obtain ⟨z,c,f⟩ := liftStep (e := e) (w := w.point) g.forget
  have h : z.col = image T o.src (L.col z.time) := by
    change (atEnv e z).col = image T o.src (L.col (atEnv e z).time)
    rw [f,o.col]
  exact ⟨⟨z,o.src,o.row,h⟩,⟨c.1,c.2.1,g.2.2⟩,sameSite (src := over e ⟨z,o.src,o.row,h⟩) (dst := o) f rfl⟩

theorem fromMove (g : Pinned.Move (over e w) o) :
    ∃ y, Pinned.Move w y ∧ over e y = o := by
  obtain ⟨j,r,c,t,a⟩ := g
  have col : o.point.col = image T j w.point.col := by
    rw [o.col,t]
    change image T o.src (L.col w.point.time) = _
    rw [w.col]
    exact c.image_eq _
  have sm : lt (T.action j (w.point.col (num 0))) s :=
    by rw [show T.action j (w.point.col (num 0)) = o.point.col (num 0) from
      congrFun col.symm _]; exact o.point.front.bound (zero_le _)
  have ok := (Env.slots p d).valid w.point.valid r sm
  rw [show T.action j (w.point.col (num 0)) = o.point.col (num 0) from congrFun col.symm _] at ok
  let z : Scene L p d := ⟨o.point.col,o.point.time,(Env.slots p d).push j w.point.arg,
    o.point.bound,o.point.src,o.point.front,ok⟩
  let y : Site L p d := ⟨z,o.src,o.row,o.col⟩
  refine ⟨y,⟨j,r,c,t,rfl⟩,sameSite (src := over e y) (dst := o) (samePoint (w := atEnv e z) (z := o.point) rfl rfl ?_) rfl⟩
  exact (projectPush p d e w.point.arg j).trans a.symm

noncomputable def restrictAt (e : M) (B : Test (fieldFrame L p d)) :
    Test (fieldFrame L p d) where
  holds w := B (over e w)
  stable h := B.stable (advanceOver e h)
  cov h := B.cov (moveOver e h)

noncomputable def rangeAt (e : M) (B : Test (fieldFrame L p d)) :
    Test (fieldFrame L p d) where
  holds z := ∃ w, B w ∧ over e w = z
  stable := by
    rintro m y z step ⟨w,h,rfl⟩
    obtain ⟨u,r,t⟩ := fromAdvance step
    exact ⟨u,B.stable r h,t⟩
  cov := by
    rintro y z move ⟨w,h,rfl⟩
    obtain ⟨u,r,t⟩ := fromMove move
    exact ⟨u,B.cov r h,t⟩

theorem rejectOver (e : M) (g : Reject B C) :
    Reject (restrictAt e B) (restrictAt e C) := by
  refine ⟨fun {x} => g.clash (w := over e x),?_⟩
  intro Q n cl w z path ok
  apply g.abstracted (P := rangeAt e Q) (n := n) _ (advanceOver e path) ⟨w,ok,rfl⟩
  rintro a b step ⟨⟨u,h,rfl⟩,pos⟩
  obtain ⟨v,r,_⟩ := fromAdvance step
  exact cl r ⟨h,pos⟩

#print axioms rejectOver
end LTF.TOPJOIN

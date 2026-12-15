import LTF.TOPJOIN.Drive
import LTF.TOP3.OrbitSign

/-! Select a source row as part of a world.  A time extension keeps
this row.  A move composes it with a row acting on the current world.
Forgetting the row recovers the original column and assignment. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h Y}

structure Pinned (L : Series T h H l) (P : Slots T h Y) where
  point : Point L P
  src : M
  row : Row T h src
  col : point.col = image T src (L.col point.time)

namespace Pinned
variable {w u z : Pinned L P}

def Step (n : M) (w u : Pinned L P) :=
  u.point.time = add w.point.time n ∧ u.point.arg = w.point.arg ∧ u.src = w.src

def Move (w u : Pinned L P) :=
  ∃ q, Row T h q ∧ Compose T q w.src u.src ∧ u.point.time = w.point.time ∧
    u.point.arg = P.push q w.point.arg

theorem Step.forget (e : Step n w u) : Point.Step n w.point u.point :=
  ⟨e.1,e.2.1,w.src,w.row,w.col,by rw [u.col,e.2.2]⟩

theorem Move.forget (e : Move w u) : Point.Move w.point u.point := by
  obtain ⟨q,r,c,t,a⟩ := e
  exact ⟨q,r,by rw [u.col,t,c.image_eq,w.col],a⟩

theorem Step.lim (e : Step n w u) : le (add w.point.time n) l :=
  by rw [← e.1]; exact u.point.bound

theorem Step.live (e : Step n w u) :
    lt (T.action w.src (L.col (add w.point.time n) H)) s := by
  have h := u.point.front.top
  rw [u.col,e.2.2,e.1] at h
  exact h

theorem Step.split (e : Step (add n m) w u) :
    ∃ y, Step n w y ∧ Step m y u := by
  let t := add w.point.time n
  have f : u.point.time = add t m := e.1.trans (add_assoc ..).symm
  have v : le t u.point.time := by rw [f]; exact le_add_right _ _
  have a := le_trans v u.point.bound
  have b := e.live
  rw [← e.1] at b
  have h := (L.front t a).map (L.earlier v u.point.bound b)
  have z : P.ok (image T w.src (L.col t) (num 0)) w.point.arg := by
    have q := w.point.valid
    rw [w.col] at q
    exact P.extend q (L.atMost (j := w.src) (le_add_right ..) a h.top) (h.bound (zero_le _))
  let y : Pinned L P :=
    ⟨⟨_,t,w.point.arg,a,⟨_,w.row,rfl⟩,h,z⟩,w.src,w.row,rfl⟩
  exact ⟨y,⟨rfl,rfl,rfl⟩,f,e.2.1,e.2.2⟩

def frame (L : Series T h H l) (P : Slots T h Y) : Frame M (Pinned L P) where
  Step := Step
  Move := Move
  refl w := ⟨(add_zero _).symm,rfl,rfl⟩
  split := Step.split

def pull (A : Test (Point.frame L P)) : Test (frame L P) where
  holds w := A w.point
  stable := fun e => A.stable (Step.forget e)
  cov := fun e => A.cov (Move.forget e)

theorem choose {x y : Point L P} (e : Point.Step n x y) :
    ∃ w u : Pinned L P, w.point = x ∧ u.point = y ∧ Step n w u := by
  obtain ⟨a,b,j,r,c,d⟩ := e
  exact ⟨⟨x,j,r,c⟩,⟨y,j,r,d⟩,rfl,rfl,a,b,rfl⟩

theorem descend {A : Test (Point.frame L P)} (h : Closes n (pull A)) : Closes n A := by
  intro x y e g
  obtain ⟨w,u,rfl,rfl,t⟩ := choose e
  exact h t g

end Pinned
#print axioms Pinned.descend
end LTF.TOP3.Command

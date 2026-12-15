import LTF.TOPJOIN.Pinned

/-! Signed elementarity on the original finite table.
At a synchronized extension, any command already signed on the
source assignment has the same sign on its transported assignment.
Codes may be arbitrary elements of the PA model. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h Y}

namespace Pinned
variable {w u z : Pinned L P}

noncomputable def advance (w : Pinned L P) (p : M) := T.star w.src p

theorem stepAt (drive : Drive L n p) (e : Step n w u)
    (i : M) (a : le i H) :
    T.action (w.advance p) (w.point.col i) = u.point.col i := by
  rw [w.col,u.col,e.2.2,e.1]
  unfold image advance
  rw [T.act_intertwine,drive.track _ e.lim _ a]

theorem rowAt (drive : Drive L n p) (w : Pinned L P) : Row T h (w.advance p) :=
  drive.row.lift w.point.front.base w.src

theorem roomAt (drive : Drive L n p) (e : Step n w u)
    (i : M) (a : le i H) : lt (T.action (w.advance p) (w.point.col i)) s := by
  rw [stepAt drive e _ a]
  exact u.point.front.bound a

def Follows (p : M) (w u : Pinned L P) :=
  u.point.arg = P.push (w.advance p) w.point.arg

/-- Replace just the assignment at the target. -/
def install (u : Pinned L P) (x : Y) (a : P.ok (u.point.col (num 0)) x) : Pinned L P :=
  ⟨⟨u.point.col,u.point.time,x,u.point.bound,u.point.src,u.point.front,a⟩,u.src,u.row,u.col⟩

theorem ready (drive : Drive L n p) (e : Step n w u) :
    P.ok (u.point.col (num 0)) (P.push (w.advance p) w.point.arg) := by
  rw [← stepAt drive e _ (zero_le _)]
  exact P.valid w.point.valid (rowAt drive w) (roomAt drive e _ (zero_le _))

noncomputable def transported (drive : Drive L n p) (e : Step n w u) : Pinned L P :=
  install u _ (ready drive e)

theorem transferPrefix (drive : Drive L n p) (e : Step n w u) (A : Prefix P r)
    (hr : le r H) (yes : A.test L hr w.point) :
    A.test L hr (transported drive e).point := by
  have m := roomAt drive e r hr
  have f := w.point.front.cut hr
  have moved := A.move f w.point.valid (rowAt drive w) m yes
  exact A.congr (f.map m) (u.point.front.cut hr)
    (P.valid w.point.valid (rowAt drive w) (roomAt drive e _ (zero_le _)))
    (fun i b => stepAt drive e i (le_trans b hr)) moved

variable {B : Slots T h M} {w₀ u₀ : Pinned L B}

theorem positive (drive : Drive L n p) (e : Step n w₀ u₀)
    (hi : lt d H) (ha : lt a d)
    (yes : (tests L B v hi a).pos w₀.point) :
    (tests L B v hi a).pos (transported drive e).point := by
  rw [testPos _ _ _ _ ha] at yes ⊢
  exact transferPrefix drive e _ _ yes

theorem negative (drive : Drive L n p) (e : Step n w₀ u₀)
    (hi : lt d H) (ha : lt a d)
    (no : (tests L B v hi a).neg w₀.point) :
    (tests L B v hi a).neg (transported drive e).point := by
  rw [testNeg _ _ _ _ ha] at no ⊢
  exact transferPrefix drive e _ _ no

theorem agreement (drive : Drive L n p) (e : Step n w₀ u₀)
    (v : M) (hi : lt d H) (ha : lt a d) :
    let S := tests L B v hi a
    (S.pos w₀.point → ¬ S.neg (transported drive e).point) ∧
    (S.neg w₀.point → ¬ S.pos (transported drive e).point) := by
  let S := tests L B v hi a
  exact ⟨fun y => S.reject.clash (positive drive e hi ha y),
    fun n a => S.reject.clash a (negative drive e hi ha n)⟩

end Pinned
#print axioms Pinned.agreement
end LTF.TOP3.Command

import LTF.TOPJOIN.Compress
import LTF.TOPJOIN.Transport

/-! Move a chosen earlier cut above the current point while retaining
an arbitrary prescribed suffix.  The row fixes every original old
parameter.  The two edges also carry unmoved observations of the
current point into the translated point. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h Y}

namespace Pinned
variable {w u z : Pinned L P}

noncomputable def atTime (w : Pinned L P) (i : M) := image T w.src (L.col i)

theorem earlier (w : Pinned L P) (l : lt i w.point.time) :
    Edge T h H (w.atTime i) w.point.col := by
  have m := w.point.front.top
  rw [w.col] at m
  rw [w.col]
  exact (L.edge _ _ l w.point.bound).map m

theorem Step.past (e : Step n w u) (l : lt i w.point.time) :
    lt i u.point.time := by
  rw [e.1]
  exact lt_of_lt_of_le l (le_add_right _ _)

theorem Step.atTime (e : Step n w u) (i : M) : u.atTime i = w.atTime i := by
  unfold Pinned.atTime
  rw [e.2.2]

theorem Move.time (e : Move w u) : u.point.time = w.point.time := by
  obtain ⟨_,_,_,t,_⟩ := e
  exact t

structure Cross (w y : Pinned L P) (i r q : M) : Prop where
  before : lt i w.point.time
  move : Move w y
  acts : Compose T q w.src y.src
  fixes : Row T (w.atTime i (num 0)) q
  same : y.point.col = image T q w.point.col
  arg : y.point.arg = P.push q w.point.arg
  mid : ∃ C, Edge T h H w.point.col C ∧
    ∀ a, le a r → y.atTime i a = C a

variable {y : Pinned L P}

theorem Cross.maps (a : Cross w y i r q) : y.atTime i = image T q (w.atTime i) := by
  exact a.acts.image_eq _

theorem Cross.row (a : Cross w y i r q) : Row T h q :=
  ⟨a.fixes.small,fun j l =>
    a.fixes.fix j (lt_of_lt_of_le l (w.earlier a.before).src.start)⟩

theorem Cross.range (a : Cross w y i r q) : lt (T.action q (w.point.col H)) s := by
  have h := y.point.front.top
  rw [a.same] at h
  exact h

theorem Cross.high (a : Cross w y i r q) :
    lt (w.point.col (num 0)) (y.atTime i (num 0)) := by
  obtain ⟨C,e,t⟩ := a.mid
  rw [t _ (zero_le _)]
  exact e.before (zero_le _) (zero_le _)

theorem Cross.carry (a : Cross w y i r q) (hr : le r H)
    {Z : Type} {B : Slots T h Z} {x : Z} (ok : B.ok (w.point.col (num 0)) x)
    (A : Prefix B m) (l : le m r) (v : A.holds x w.point.col) :
    A.holds x y.point.col := by
  obtain ⟨C,e,t⟩ := a.mid
  have dest := y.earlier (i := i) (by rw [a.move.time]; exact a.before)
  have m' := le_trans l hr
  have co := B.extend ok (le_of_lt (e.before (zero_le _) (zero_le _)))
    (e.dst.bound (zero_le _))
  exact A.along m' dest (B.extend ok (le_of_lt a.high) (dest.src.bound (zero_le _)))
    (A.congr (e.dst.cut m') (dest.src.cut m') co
      (fun j b => (t j (le_trans b l)).symm) (A.along m' e ok v))

theorem Step.cross (e : Step (S n) w z) (early : lt i w.point.time)
    (rank : lt r H) : ∃ q y v, Cross w y i r q ∧ Step n y v := by
  obtain ⟨u,a,b⟩ := Step.split (n := n) (m := num 1) e
  have final := Point.forward b.forget zero_lt_one
  have ends := z.earlier (e.past early)
  rw [e.atTime] at ends
  obtain ⟨q,f⟩ := ends.atPos r rank
  have row : Row T h q :=
    ⟨f.row.small,fun j hi => f.row.fix _ (lt_of_lt_of_le hi ends.src.start)⟩
  have sm := lt_of_le_of_lt (le_trans
    (T.act_mono (le_of_lt (final.before (le_refl _) (le_of_lt rank)))) f.guard)
    (ends.dst.bound (succ_le_of_lt rank))
  obtain ⟨k,c⟩ := compose T q w.src
  have d : Compose T q u.src k := by rw [a.2.2]; exact c
  have low : lt (T.action q (w.point.col H)) s := by
    rcases zero_le n with h|h
    · exact lt_of_le_of_lt (T.act_mono (le_of_lt
        ((Point.forward a.forget h).before (le_refl _) (le_refl _)))) sm
    rw [← h] at a
    rw [Point.same a.forget]
    exact sm
  obtain ⟨y,m,sy,ty,cy,ay⟩ := translate w row c low
  obtain ⟨v,_,sv,tv,_,av⟩ := translate u row d sm
  have g : y.atTime i = image T q (w.atTime i) := by
    unfold Pinned.atTime
    rw [sy,c.image_eq]
  refine ⟨q,y,v,⟨early,m,by rw [sy]; exact c,f.row,cy,ay,
    ⟨z.point.col,Point.forward e.forget (zero_lt_succ _),?_⟩⟩,
    ⟨?_,?_,sv.trans sy.symm⟩⟩
  · intro j l
    rw [g]
    exact f.agree j l
  · rw [tv,ty,a.1]
  rw [av,ay,a.2.1]

end Pinned
#print axioms Pinned.Cross.carry
#print axioms Pinned.Step.cross
end LTF.TOP3.Command

import LTF.TOPJOIN.Pinned

/-! Last-edge compression with an explicit choice of source row.
The image interval uses one composite from beginning to end. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h Y}

namespace Pinned
variable {w u z : Pinned L P}

theorem translate (w : Pinned L P) (r : Row T h j) (c : Compose T j w.src k)
    (sm : lt (T.action j (w.point.col H)) s) :
    ∃ y, Move w y ∧ y.src = k ∧ y.point.time = w.point.time ∧
      y.point.col = image T j w.point.col ∧ y.point.arg = P.push j w.point.arg := by
  obtain ⟨a,_,t,m,e⟩ := Point.translate w.point r sm
  have g : a.col = image T k (L.col a.time) := by rw [m,t,w.col,c.image_eq]
  exact ⟨⟨a,k,c.row r w.row,g⟩,⟨j,r,c,t,e⟩,rfl,t,m,e⟩

theorem Step.move (e : Step n w u) (r : Row T h j)
    (sm : lt (T.action j (u.point.col H)) s) :
    ∃ y z, Move w y ∧ Step n y z ∧ y.point.col = image T j w.point.col ∧
      y.point.arg = P.push j w.point.arg := by
  obtain ⟨k,c⟩ := compose T j w.src
  have f : Compose T j u.src k := by rw [e.2.2]; exact c
  have top : lt (T.action k (L.col u.point.time H)) s := by
    rw [f.action]
    rw [u.col] at sm
    exact sm
  have le' : le w.point.time u.point.time := by rw [e.1]; exact le_add_right _ _
  have early : lt (T.action j (w.point.col H)) s := by
    have b := L.earlier le' u.point.bound top
    rw [c.action] at b
    rw [w.col]
    exact b
  obtain ⟨y,x,sy,ty,cy,ay⟩ := translate w r c early
  obtain ⟨z,_,sz,tz,_,az⟩ := translate u r f sm
  refine ⟨y,z,x,⟨?_,?_,sz.trans sy.symm⟩,cy,ay⟩
  · rw [tz,ty,e.1]
  rw [az,ay,e.2.1]

theorem Step.compress (e : Step (S n) w z) (hr : lt r H)
    (hj : Row T h j) (sm : lt (T.action j (z.point.col (S r))) s) :
    ∃ y v, Move w y ∧ Step n y v ∧
      (∀ i, le i r → y.point.col i = T.action j (z.point.col i)) ∧
      y.point.arg = P.push j z.point.arg := by
  obtain ⟨u,a,b⟩ := Step.split (n := n) (m := num 1) e
  have last := Point.forward b.forget zero_lt_one
  have first := Point.forward e.forget (zero_lt_succ _)
  obtain ⟨q,g⟩ := first.atPos r hr
  have r₀ : Row T h q :=
    ⟨g.row.small,fun i hi => g.row.fix i (lt_of_lt_of_le hi w.point.front.start)⟩
  obtain ⟨p,c⟩ := compose T j q
  have k : lt (T.action p (u.point.col H)) s := by
    rw [c.action]
    exact lt_of_le_of_lt (T.act_mono (le_trans (T.act_mono (le_of_lt
      (last.before (le_refl _) (le_of_lt hr)))) g.guard)) sm
  obtain ⟨y,v,m,d,eq,arg⟩ := a.move (c.row hj r₀) k
  refine ⟨y,v,m,d,?_,?_⟩
  · intro i hi
    rw [eq,c.image_eq]
    exact congrArg (T.action j) (g.agree i hi)
  have atzero : lt (T.action p (w.point.col (num 0))) s := by
    rw [c.action,g.agree _ (zero_le _)]
    exact ((z.point.front.cut (succ_le_of_lt hr)).map sm).bound (zero_le _)
  rw [arg,← P.mul w.point.valid hj r₀ c atzero,P.fixed w.point.valid g.row,e.2.1]

theorem reject (A : Prefix P r) (L : Series T h H l) (hr : lt r H) :
    Reject (pull (A.test L (le_of_lt hr))) (pull (A.deny.test L (succ_le_of_lt hr))) := by
  constructor
  · intro w
    exact A.clash (w.point.front.cut (succ_le_of_lt hr)) w.point.valid
  intro Q n cl w u e good
  change Step (S n) w u at e
  intro j hj small yes
  obtain ⟨y,z,m,d,eq,arg⟩ := e.compress hr hj small
  apply cl d
  refine ⟨Q.cov m good,?_⟩
  have g := ((u.point.front.cut (succ_le_of_lt hr)).map small).cut (le_of_lt (lt_succ_self _))
  change A.holds y.point.arg y.point.col
  rw [arg]
  exact A.congr g (y.point.front.cut (le_of_lt hr))
    (P.valid u.point.valid hj (g.bound (zero_le _))) (fun i hi => (eq i hi).symm) yes

end Pinned
#print axioms Pinned.reject
end LTF.TOP3.Command

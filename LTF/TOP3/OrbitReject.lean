import LTF.TOP3.OrbitTests

/-! Compression at the last successor of an internal interval. A row
acting on a short prefix there can be pulled back to a row acting on
the entire preceding interval with all of its column heights. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j : M} {T : Table s t}
variable {P : Slots T h X} {L : Series T h H l} {w u v : Point L P}

namespace Point

theorem stepImage (e : Step n w u) (hj : Row T h j)
    (b : lt (T.action j (u.col H)) s) :
    ∃ y z, Move w y ∧ Step n y z ∧ y.col = image T j w.col ∧
      y.arg = P.push j w.arg := by
  obtain ⟨time,arg,q,row,src,dst⟩ := e
  have le' : le w.time u.time := by rw [time]; exact le_add_right _ _
  obtain ⟨p,comp⟩ := compose T j q
  have bound : lt (T.action p (L.col u.time H)) s := by
    rw [comp.action]
    rw [dst] at b
    exact b
  have start : lt (T.action j (w.col H)) s := by
    have small := L.earlier le' u.bound bound
    rw [comp.action] at small
    rw [src]
    exact small
  obtain ⟨y,m,yt,yc,ya⟩ := translate w hj start
  obtain ⟨z,_,zt,zc,za⟩ := translate u hj b
  refine ⟨y,z,m,⟨?_,?_,p,comp.row hj row,?_,?_⟩,yc,ya⟩
  · rw [yt,zt,time]
  · rw [ya,za,arg]
  · rw [yc,yt,comp.image_eq,src]
  · rw [zc,zt,comp.image_eq,dst]

theorem compress (whole : Step (S n) w v) (f : Step n w u) (e : Step (num 1) u v)
    (hr : lt r H) (hj : Row T h j) (small : lt (T.action j (v.col (S r))) s) :
    ∃ y z, Move w y ∧ Step n y z ∧
      (∀ i, le i r → y.col i = T.action j (v.col i)) ∧ y.arg = P.push j v.arg := by
  have last := forward e zero_lt_one
  have first := forward whole (zero_lt_succ _)
  obtain ⟨q,a⟩ := first.atPos r hr
  have b : Row T h q :=
    ⟨a.row.small,fun i hi => a.row.fix i (lt_of_lt_of_le hi w.front.start)⟩
  obtain ⟨p,c⟩ := compose T j q
  have k : lt (T.action p (u.col H)) s := by
    rw [c.action]
    exact lt_of_le_of_lt (T.act_mono (le_trans (T.act_mono (le_of_lt
      (last.before (le_refl _) (le_of_lt hr)))) a.guard)) small
  obtain ⟨y,z,m,d,eq,arg⟩ := stepImage f (c.row hj b) k
  refine ⟨y,z,m,d,?_,?_⟩
  · intro i hi
    rw [eq,c.image_eq]
    exact congrArg (T.action j) (a.agree i hi)
  · have atzero : lt (T.action p (w.col (num 0))) s := by
      rw [c.action,a.agree _ (zero_le _)]
      exact ((v.front.cut (succ_le_of_lt hr)).map small).bound (zero_le _)
    rw [arg,← P.mul w.valid hj b c atzero,P.fixed w.valid a.row,e.2.1,f.2.1]

theorem splitEnd (e : Step (S n) w v) :
    ∃ u, Step n w u ∧ Step (num 1) u v := by
  apply Point.split
  rw [numeral 0,add_succ,add_zero]
  exact e

end Point

theorem Prefix.reject (A : Prefix P r) (L : Series T h H l) (hr : lt r H) :
    Reject (A.test L (le_of_lt hr)) (A.deny.test L (succ_le_of_lt hr)) := by
  constructor
  · intro w
    exact A.clash (w.front.cut (succ_le_of_lt hr)) w.valid
  · intro Q n cl w v step good
    change Point.Step (S n) w v at step
    intro j hj small yes
    obtain ⟨u,f,e⟩ := Point.splitEnd step
    obtain ⟨y,z,m,d,eq,arg⟩ := Point.compress step f e hr hj small
    apply cl d
    refine ⟨Q.cov m good,?_⟩
    have g := ((v.front.cut (succ_le_of_lt hr)).map small).cut (le_of_lt (lt_succ_self _))
    change A.holds y.arg y.col
    rw [arg]
    exact A.congr g (y.front.cut (le_of_lt hr))
      (P.valid v.valid hj (g.bound (zero_le _))) (fun i hi => (eq i hi).symm) yes

#print axioms Prefix.reject
end LTF.TOP3.Command

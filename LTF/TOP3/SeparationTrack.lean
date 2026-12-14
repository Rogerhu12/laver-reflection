import LTF.TOP3.HereditaryInstance
import LTF.TOP3.SeparationLogic
import LTF.TOP3.NameAtoms

/-! Follow one selected name through a time extension and a row
move. Only the output and the argument slots may be overwritten. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

structure Following (w : Point L (Env.slots p d)) (y k n : M)
    (z : Point L (Env.slots p d)) (j : M) : Prop where
  row : Row T h j
  edge : Edge T h H (image T j w.col) z.col
  fits : le (T.action j (S (w.col H))) (z.col (num 0))
  value : Env.At d b z.arg k (P.push j y)
  kept : ∀ i, i ≠ k → i ≠ n → ∀ x, Env.At d b w.arg i x → Env.At d b z.arg i (P.push j x)

theorem Following.later {m : M} (g : Following w y k n u j) (e : Point.Step m u z) :
    Following w y k n z j := by
  have a : Edge T h H (image T j w.col) z.col := by
    rcases zero_le m with l|l
    · exact g.edge.trans (Point.forward e l)
    rw [← l] at e
    rw [← Point.same e]
    exact g.edge
  refine ⟨g.row,a,?_,?_,?_⟩
  · rcases zero_le m with l|l
    · exact le_trans g.fits (le_of_lt ((Point.forward e l).before (zero_le _) (zero_le _)))
    rw [← l] at e
    rw [← Point.same e]
    exact g.fits
  · rw [e.2.1]
    exact g.value
  · rw [e.2.1]
    exact g.kept

theorem Following.shift (g : Following w y k n u j) (o : P.ok (S (w.col H)) y)
    (e : Point.Move u z) : ∃ v, Following w y k n z v := by
  obtain ⟨q,row,col,arg⟩ := e
  obtain ⟨v,m⟩ := compose T q j
  have lim : lt (T.action q (u.col H)) s := by
    change lt (image T q u.col H) s
    rw [← col]
    exact z.front.top
  have small := (u.front.map lim).bound (zero_le _)
  have fit : le (T.action v (S (w.col H))) (z.col (num 0)) := by
    rw [m.action,col]
    exact T.act_mono g.fits
  refine ⟨v,m.row row g.row,?_,fit,?_,?_⟩
  · rw [m.image_eq,col]
    exact g.edge.map lim
  · have k := lt_of_le_of_lt fit (z.front.bound (zero_le _))
    rw [← P.mul o row g.row m k,arg]
    exact Env.moved p u.valid row small g.value
  intro i a b x t
  have low := lt_of_le_of_lt (T.act_mono (le_trans (w.front.mono (zero_le _) (le_refl _))
    (le_of_lt (lt_succ_self _)))) (lt_of_le_of_lt fit (z.front.bound (zero_le _)))
  rw [← P.mul (Env.Good.ok w.valid t) row g.row m low,arg]
  exact Env.moved p u.valid row small (g.kept i a b x t)

def trackName (w : Point L (Env.slots p d)) (o : P.ok (S (w.col H)) y)
    (k n : M) : Test (Point.frame L (Env.slots p d)) where
  holds z := ∃ j, Following w y k n z j
  stable := by
    rintro _ _ _ e ⟨j,t⟩
    exact ⟨j,t.later e⟩
  cov := by
    rintro _ _ e ⟨j,t⟩
    exact t.shift o e

theorem enter (w : Point L (Env.slots p d)) (o : P.ok (S (w.col H)) y)
    (e : Point.Step (num 1) w u) (k : M) (hk : lt k d) :
    ∃ z, (Env.edit p d).under k u z ∧ trackName w o k k z := by
  have h := Point.forward e zero_lt_one
  have l := succ_le_of_lt h.sep
  have small := h.dst.bound (zero_le _)
  have bound : ∀ i, le (w.col i) s := by
    obtain ⟨q,_,a⟩ := w.src
    rw [a]
    exact fun _ => T.action_bound ..
  have same : image T (num 0) w.col = w.col := funext fun i => T.atZero (bound i)
  obtain ⟨f,v,t,m⟩ := Env.install p u.valid hk (P.extend o l small)
  let z : Point L (Env.slots p d) := ⟨u.col,u.time,f,u.bound,u.src,u.front,v⟩
  refine ⟨z,⟨rfl,rfl,t⟩,num 0,Row.zero T w.front.base,?_,?_,?_,?_⟩
  · rw [same]
    exact h
  · rw [T.atZero (le_of_lt (lt_of_le_of_lt l small))]
    exact l
  · rw [P.unit o]
    exact m
  intro i ne _ x a
  rw [P.unit (Env.Good.ok w.valid a)]
  apply (t i ne x).mp
  rw [e.2.1]
  exact a

theorem Following.atArg {n' : M} (g : Following w y k n u j) (ne : k ≠ n')
    (e : (Env.edit p d).under n' u z) (l : n = k) : Following w y k n' z j := by
  subst n
  refine ⟨g.row,?_,?_,(e.2.2 k ne _).mp g.value,?_⟩
  · rw [← e.2.1]
    exact g.edge
  · rw [← e.2.1]
    exact g.fits
  exact fun i a b x t => (e.2.2 i b _).mp (g.kept i a a x t)

#print axioms enter
#print axioms trackName
end LTF.TOP3.Command.Heredity

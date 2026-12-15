import LTF.TOP2.LanguageFullCover
import LTF.TOP3.FullZF

/-!
# Parameters retained during the two universal tests of collection

The output set is already installed. An input and a possible
witness may be changed independently of that set and all the
matrix parameters. Both changes must respect the same row.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


structure Track (w : Assign c g p d) (a k : M) (u : Assign c g p d) (j : M) : Prop
    extends Shelter.Pin w a k u j where
  kept : ∀ i, i ≠ k → i ≠ num 0 → i ≠ num 1 →
    ∀ x, Env.At d b w.arg i x → Env.At d b u.arg i (P.push j x)

theorem start (tr : Following w a k (num 0) u j) (ne : k ≠ num 1)
    (change : (Env.edit (finite g p) d).under (num 1) u o) : Track w a k o j := by
  have t : Shelter.Pin w a k u j := ⟨tr.row,tr.edge,tr.fits,tr.value⟩
  exact ⟨t.edit ne change,fun i h n m x e => (change.2.2 i m _).mp (tr.kept i h n x e)⟩

theorem Track.later (tr : Track w a k u j) (step : Point.Step n u o) :
    Track w a k o j := by
  refine ⟨tr.toPin.later step,?_⟩
  rw [step.2.1]
  exact tr.kept

theorem Track.shift (tr : Track w a k u j) (ok : (slots g p).ok (S (w.col H)) a)
    (e : Point.Move u o) : ∃ r, Track w a k o r := by
  obtain ⟨q,row,col,arg⟩ := e
  obtain ⟨r,m⟩ := compose T q j
  have lim : lt (T.action q (u.col H)) s := by
    change lt (image T q u.col H) s
    rw [← col]
    exact o.front.top
  have small := (u.front.map lim).bound (zero_le _)
  have fit : le (T.action r (S (w.col H))) (o.col (num 0)) := by
    rw [m.action,col]
    exact T.act_mono tr.fits
  have top := lt_of_le_of_lt fit (o.front.bound (zero_le _))
  refine ⟨r,⟨m.row row tr.row,?_,fit,?_⟩,?_⟩
  · rw [m.image_eq,col]
    exact tr.edge.map lim
  · rw [← P.mul (oldOk g ok) row tr.row m top,arg]
    exact Env.moved (finite g p) u.valid row small tr.value
  intro i h n z x t
  have low := lt_of_le_of_lt (T.act_mono (le_trans (w.front.mono (zero_le _) (le_refl _))
    (le_of_lt (lt_succ_self _)))) top
  rw [← P.mul (oldOk g (Env.Good.ok w.valid t)) row tr.row m low,arg]
  exact Env.moved (finite g p) u.valid row small (tr.kept i h n z x t)

def watch (w : Assign c g p d) (rep : Shelter.Prepared w a) (k : M) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds z := ∃ j, Track w a k z j
  stable := by
    rintro _ _ _ e ⟨j,t⟩
    exact ⟨j,t.later e⟩
  cov := by
    rintro _ _ e ⟨j,t⟩
    exact t.shift rep.1 e

#print axioms start
#print axioms watch
end LTF.TOP3.Command.Heredity.Expiry.Gather

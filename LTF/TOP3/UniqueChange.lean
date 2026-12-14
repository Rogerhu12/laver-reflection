import LTF.TOP3.RelativeAgreement
import LTF.TOP3.EnvEdit
import LTF.TOP3.CommandDelay

/-! A single step changes all representatives of the same assignment
in parallel. Movement of the chosen assignment can use any time
index that represents its new column. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

abbrev Alt (i : M) (w u : Point L (Env.slots p d)) :=
  (Env.edit p d).under i w u

theorem reverse (e : Alt i w u) : Alt i u w :=
  ⟨e.1.symm,e.2.1.symm,Env.Off.symm e.2.2⟩

theorem follow (e : Alt i w u) (k : Alt i u v) : Alt i w v :=
  ⟨e.1.trans k.1,e.2.1.trans k.2.1,Env.Off.trans e.2.2 k.2.2⟩

theorem act (e : Alt i w u) (row : Row T h j)
    (col : v.col = image T j w.col) (arg : v.arg = Env.act p d j w.arg) :
    ∃ o, Alt i v o ∧ Point.Move u o ∧ o.arg = Env.act p d j u.arg := by
  have low : lt (T.action j (u.col (num 0))) s := by
    rw [← e.2.1]
    change lt (image T j w.col (num 0)) s
    rw [← col]
    exact v.front.bound (zero_le _)
  have good : Env.Good P d b (v.col (num 0)) (Env.act p d j u.arg) := by
    rw [col,e.2.1]
    exact Env.valid p u.valid row low
  let o : Point L (Env.slots p d) :=
    ⟨v.col,v.time,_,v.bound,v.src,v.front,good⟩
  refine ⟨o,⟨rfl,rfl,?_⟩,⟨j,row,?_,rfl⟩,rfl⟩
  · rw [arg]
    exact Env.Off.act p e.2.2 j
  change v.col = image T j u.col
  rw [col,e.2.1]

def project (i : M) (A : Test (Point.frame L (Env.slots p d))) :
    Test (Point.frame L (Env.slots p d)) where
  holds w := ∃ u, Alt i w u ∧ A u
  stable := by
    rintro n w v e ⟨u,h,q⟩
    obtain ⟨o,k,r⟩ := ((Env.edit p d).changes L i).lift e trivial h
    exact ⟨o,r,A.stable k q⟩
  cov := by
    rintro w v ⟨j,row,col,arg⟩ ⟨u,h,q⟩
    obtain ⟨o,k,r,_⟩ := act h row col arg
    exact ⟨o,k,A.cov r q⟩

theorem transfer (e : Alt i w u) (test : project i A w) : project i A u := by
  obtain ⟨v,t,q⟩ := test
  exact ⟨v,follow (reverse e) t,q⟩

theorem atNew (e : Alt i w u) (k : Alt j w v) (lo : lt j d) (ne : i ≠ j) :
    ∃ o, Alt j u o ∧ Alt i v o := by
  obtain ⟨x,tx⟩ := Env.Good.get v.valid lo
  have ok : P.ok (u.col (num 0)) x := by
    rw [← e.2.1,k.2.1]
    exact Env.Good.ok v.valid tx
  obtain ⟨f,g,a,z⟩ := Env.install p u.valid lo ok
  let o : Point L (Env.slots p d) := ⟨u.col,u.time,f,u.bound,u.src,u.front,g⟩
  refine ⟨o,⟨rfl,rfl,a⟩,k.1.symm.trans e.1,k.2.1.symm.trans e.2.1,?_⟩
  intro t no y
  by_cases q : t = j
  · subst t
    constructor
    · intro q
      rw [Env.Good.unique v.valid q tx]
      exact z
    · intro q
      rw [g.unique q z]
      exact tx
  exact ((k.2.2 _ q _).symm.trans (e.2.2 _ no _)).trans (a _ q _)

#print axioms project
#print axioms atNew
end LTF.TOP3.Command.Heredity.Unique

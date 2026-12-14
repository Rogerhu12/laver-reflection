import LTF.TOP3.CommandRelation
import LTF.TOP3.EnvMatch
import LTF.TOP3.RelativeTrace

/-! Relate assignments at one time and one column by their values
at every internal variable. The comparison need not be transitive
at that time. Only symmetry, reflexivity and preservation are used. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l b d n i j : M}
    {T : Table s t} {L : Series T h H l} {P : Slots T h M}
    {p : Finite P b}

structure Comparison (L : Series T h H l) (P : Slots T h M) where
  holds : (M → M) → M → M → Prop
  read : ∃ B : M → M → M → M → Prop, Definable₄ B ∧
    ∀ {i j x y}, Active L P H i j x → Active L P H i j y →
      (B i j x y ↔ holds (image T j (L.col i)) x y)
  self : ∀ {C x}, Relative.Trace L (num 0) C C → P.ok (C (num 0)) x → holds C x x
  symm : ∀ {C x y}, Relative.Trace L (num 0) C C → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    holds C x y → holds C y x
  along : ∀ {C D x y}, Edge T h H C D → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    holds C x y → holds D x y
  push : ∀ {C x y j}, Front s h H C → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    Row T h j → lt (T.action j (C H)) s →
    holds C x y → holds (image T j C) (P.push j x) (P.push j y)

namespace Comparison

def same (e : Comparison L P) (d b : M) (C : M → M) (a g : M) :=
  ∀ i x y, At d b a i x → At d b g i y → e.holds C x y

variable {w v u z : Point L (slots p d)}

def sync (e : Comparison L P) (w u : Point L (slots p d)) :=
  w.time = u.time ∧ w.col = u.col ∧ e.same d b w.col w.arg u.arg

private theorem stationary (w : Point L (slots p d)) : Relative.Trace L (num 0) w.col w.col :=
  Relative.Trace.ofStep (u := w) (v := w) ((Point.frame L (slots p d)).refl w)

private theorem okRight (e : Comparison L P) (r : e.sync w u) :
    Good P d b (w.col (num 0)) u.arg := by
  rw [r.2.1]
  exact u.valid

private theorem keep (e : Comparison L P) (a : Point.Step n w v) (r : e.sync w u) :
    ∃ z, Point.Step n u z ∧ e.sync v z := by
  have f : Good P d b (w.col (num 0)) w.arg := w.valid
  have g := e.okRight r
  have ext : le (w.col (num 0)) (v.col (num 0)) ∧ e.same d b v.col w.arg u.arg := by
    rcases zero_le n with pos|eq
    · have m := Point.forward a pos
      exact ⟨le_of_lt (m.before (zero_le _) (zero_le _)),
        fun i x y h k => e.along m (f.ok h) (g.ok k) (r.2.2 i x y h k)⟩
    rw [← eq] at a
    rw [← Point.same a]
    exact ⟨le_refl _,r.2.2⟩
  let z : Point L (slots p d) :=
    ⟨v.col,v.time,u.arg,v.bound,v.src,v.front,g.extend ext.1 (v.front.bound (zero_le _))⟩
  obtain ⟨time,arg,j,row,src,dst⟩ := a
  refine ⟨z,⟨?_,rfl,j,row,?_,dst⟩,rfl,rfl,?_⟩
  · change v.time = add u.time n
    rw [← r.1,time]
  · rw [← r.2.1,← r.1,src]
  · change e.same d b v.col v.arg u.arg
    rw [arg]
    exact ext.2

private theorem transport (e : Comparison L P) (a : Point.Move w v) (r : e.sync w u) :
    ∃ z, Point.Move u z ∧ e.sync v z := by
  obtain ⟨j,row,col,arg⟩ := a
  have m := v.front.top
  rw [col] at m
  have f : Good P d b (w.col (num 0)) w.arg := w.valid
  have g := e.okRight r
  have y : Good P d b (v.col (num 0)) (act p d j u.arg) := by
    rw [col]
    exact valid p g row ((w.front.map m).bound (zero_le _))
  let z : Point L (slots p d) := ⟨v.col,v.time,_,v.bound,v.src,v.front,y⟩
  refine ⟨z,⟨j,row,?_,rfl⟩,rfl,rfl,?_⟩
  · change v.col = image T j u.col
    rw [← r.2.1,col]
  · change e.same d b v.col v.arg (act p d j u.arg)
    rw [col,arg]
    intro i x y a b'
    obtain ⟨_,_,q,l,rfl⟩ := ((acts p d j w.arg).2 i x).mp a
    obtain ⟨_,_,k,z,rfl⟩ := ((acts p d j u.arg).2 i y).mp b'
    exact e.push w.front (f.ok l) (g.ok z) row m (r.2.2 i q k l z)

def paired (e : Comparison L P) (p : Finite P b) (d : M) :
    Parallel (Point.frame L (slots p d)) where
  rel := e.sync
  step a r := e.keep a r
  move a r := e.transport a r
  symm := by
    intro w u r
    have f : Good P d b (w.col (num 0)) w.arg := w.valid
    refine ⟨r.1.symm,r.2.1.symm,?_⟩
    rw [← r.2.1]
    intro i x y a g
    exact e.symm (stationary w) (f.ok g) ((e.okRight r).ok a) (r.2.2 i y x g a)

theorem updates (e : Comparison L P) (p : Finite P b) (l : lt i d) :
    (e.paired p d).Updates ((edit p d).under i) := by
  intro w u t r hit
  change e.sync w u at r
  have ok : Good P d b (t.col (num 0)) t.arg := t.valid
  rw [← hit.2.1] at ok
  obtain ⟨x,hx⟩ := ok.get l
  obtain ⟨f,h,g,a⟩ := install p (e.okRight r) l (ok.ok hx)
  let y : Point L (slots p d) := ⟨w.col,w.time,f,w.bound,w.src,w.front,h⟩
  refine ⟨y,⟨r.1.symm,r.2.1.symm,g⟩,hit.1.symm,hit.2.1.symm,?_⟩
  change e.same d b t.col t.arg f
  rw [← hit.2.1]
  intro j z v az av
  by_cases eq : j = i
  · subst j
    rw [ok.unique az hx,h.unique av a]
    exact e.self (stationary w) (ok.ok hx)
  exact r.2.2 j z v ((hit.2.2 j eq z).mpr az) ((g j eq v).mpr av)

#print axioms updates
end Comparison
end LTF.TOP3.Command.Env

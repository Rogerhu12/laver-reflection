import LTF.TOP3.MatrixRefl

/-! Compare two assignments at one column and age. Updating a
variable on one side is matched by installing the same witness
on the other. All unchanged coordinates retain their comparison. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


def Joint (J : Scale L E A (S K)) (p : Env.Finite P b) (d j : M)
    (w z : StateAt L (slots p d) K j) :=
  w.1.time = z.1.time ∧ w.1.col = z.1.col ∧ w.2 = z.2 ∧
    ∃ k, Index w k ∧ ∀ i x y, At d b w.1.arg i x → At d b z.1.arg i y →
      (J.level (S k)).holds (x,y) w.1.col

namespace Joint

theorem reverse (a : Joint J p d j w z) : Joint J p d j z w := by
  obtain ⟨time,col,age,k,e,m⟩ := a
  have q := Scale.incLe (indexBound e)
  have u : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have v : Env.Good P d b (z.1.col (num 0)) z.1.arg := z.1.valid
  rw [← col] at v
  refine ⟨time.symm,col.symm,age.symm,k,?_,?_⟩
  · unfold Index
    rw [← age]
    exact e
  intro i y x f g
  rw [← col]
  exact J.symm q (sight (w := w) (J.low q)) (u.ok g) (v.ok f) (m i x y g f)

theorem step (a : Joint J p d j w z) (s₀ : (Space L (slots p d) K j).Step n w w') :
    ∃ z', (Space L (slots p d) K j).Step n z z' := by
  have step : Point.Step n w.1 w'.1 := s₀.1
  have t := z.1.valid
  rw [← a.2.1] at t
  have valid := (Trace.ofStep step).keep (P := slots p d) (x := z.1.arg) t
  let v : Point L (slots p d) := ⟨w'.1.col,w'.1.time,z.1.arg,w'.1.bound,w'.1.src,w'.1.front,valid⟩
  refine ⟨(v,w'.2),?_,?_⟩
  · change Point.Step n z.1 v
    obtain ⟨time,_,i,r,l,k⟩ := step
    exact ⟨by rw [← a.1]; exact time,rfl,i,r,by rw [← a.1,← a.2.1]; exact l,k⟩
  change (Stack.frame K j).Step n z.2 w'.2
  rw [← a.2.2.1]
  exact s₀.2

theorem install (a : Joint J p d j w z) (l : lt i d) (t : Update (edit p d) i z z') :
    ∃ w', Update (edit p d) i w w' ∧ Joint J p d j w' z' := by
  obtain ⟨time,col,age,k,e,m⟩ := a
  obtain ⟨⟨t',c',off⟩,age'⟩ := t
  change Off d b i z.1.arg z'.1.arg at off
  have q := Scale.incLe (indexBound e)
  have u : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have v : Env.Good P d b (z'.1.col (num 0)) z'.1.arg := z'.1.valid
  rw [← c',← col] at v
  obtain ⟨x,f⟩ := v.get l
  obtain ⟨y,g,h,k'⟩ := Env.install p u l (v.ok f)
  let r : Point L (slots p d) := ⟨w.1.col,w.1.time,y,w.1.bound,w.1.src,w.1.front,g⟩
  refine ⟨(r,w.2),⟨⟨rfl,rfl,h⟩,rfl⟩,time.trans t',col.trans c',age.trans age',k,e,?_⟩
  intro j a b p₁ p₂
  by_cases n : j = i
  · subst j
    rw [g.unique p₁ k',v.unique p₂ f]
    exact J.refl q (sight (w := w) (J.low q)) (v.ok f)
  exact m j a b ((h j n a).mpr p₁) ((off j n b).mpr p₂)

end Joint

#print axioms Joint.reverse
#print axioms Joint.step
#print axioms Joint.install
end LTF.TOP3.Command.Age.Matrix
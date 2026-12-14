import LTF.TOP3.ColumnDef

/-! A pair of matching lookup relations suffices for either atomic
predicate. The column parameter of membership is literally the same
on both sides. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}

def Correspond (d b : M) (R : M → M → Prop) (i j : M) :=
  ∀ e f, R e f → ∀ z, At d b e i z ↔ At d b f j z

theorem distinct (d b : M) (h : i ≠ x) : Correspond d b (Off d b x) i i :=
  fun _ _ m => m i h

theorem replaced (d b x y i : M) : Correspond d b (Rename d b x y) i (ren x y i) := by
  intro e f h
  by_cases a : i = x
  · rw [ren,if_pos a,a]
    exact h.2
  rw [ren,if_neg a]
  exact h.1 i a

variable (g : Command.Good L (edit p d) (atom L d b m) v d)
include g

theorem eqMatch (a : lt (equal x y) d) (u : lt (equal i j) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (equal x y) (equal i j) := by
  have e : depth (equal x y) = depth (equal i j) := by rw [depthEq,depthEq]
  refine ⟨e,?_⟩
  intro n t z w f h k
  have hz := eqAt g a f
  rw [e] at h
  rw [hz,eqAt g u h]
  exact exists_congr fun l => and_congr (r z w k l) (q z w k l)

theorem memMatch (a : lt (LTF.H.pack 1 [x,y]) d) (u : lt (LTF.H.pack 1 [i,j]) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (LTF.H.pack 1 [x,y]) (LTF.H.pack 1 [i,j]) := by
  have e : depth (LTF.H.pack 1 [x,y]) = depth (LTF.H.pack 1 [i,j]) := by rw [depthMem,depthMem]
  refine ⟨e,?_⟩
  intro n t z w f h k
  have hz := memAt g a f
  rw [e] at h
  rw [hz,memAt g u h]
  exact exists_congr fun l => exists_congr fun l' =>
    and_congr (r z w k l) (and_congr (q z w k l') Iff.rfl)

#print axioms eqMatch
#print axioms memMatch
end LTF.TOP3.Command.Env

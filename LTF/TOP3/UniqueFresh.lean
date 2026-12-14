import LTF.TOP3.UniqueEqual

/-! The extra variable in the uniqueness matrix is fresh. Editing
that slot preserves both solutions, including the distinction
between the outputs witnessed at the original column. -/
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

variable {E : Relation P r} {hi : le (S r) H}

def disagreement (E : Relation P r) (hi : le (S r) H)
    (A : Test (Point.frame L (Env.slots p d))) :=
  project (num 1) (joint E hi A A)

theorem editOther (ne : i ≠ num 1) (small : lt i d)
    (fresh : Unchanged (Test.top _) ((Env.edit p d).under i) (f a))
    (e : Alt i w v) (q : disagreement E hi (f a).pos w) :
    disagreement E hi (f a).pos v := by
  obtain ⟨u,h,o,x,y,t⟩ := q
  obtain ⟨u',s,h'⟩ := atNew h e small (Ne.symm ne)
  obtain ⟨o',r,k'⟩ := atNew (follow h t.same) e small (Ne.symm ne)
  refine ⟨u',h',o',x,y,follow (reverse h') k',
    fresh trivial s trivial t.left,fresh trivial r trivial t.right,
    (s.2.2 _ (Ne.symm ne) _).mp t.outL,(r.2.2 _ (Ne.symm ne) _).mp t.outR,?_⟩
  rw [← s.2.1]
  exact t.split

def limit (a i : M) := quant (num 1) (arrow a (equal (num 1) i))

theorem notLimit (lo : le n m) (read : Reads J n f i)
    (small : lt i d) (ne : i ≠ num 1)
    (g : Logic d (Test.top _) f (Env.edit p d).under)
    (low : lt (limit a i) d) :
    Closes (num 8) ((disagreement (J.mem n) (J.forbid lo) (f a).pos).both
      (f (limit a i)).pos) := by
  rintro w v step ⟨⟨u,h,test⟩,yes⟩
  obtain ⟨o,r,_⟩ := ((Env.edit p d).changes L (num 1)).lift step trivial h
  exact bothOutputs lo read small ne g low r ⟨⟨w,reverse h,yes⟩,test⟩

#print axioms editOther
#print axioms notLimit
end LTF.TOP3.Command.Heredity.Unique

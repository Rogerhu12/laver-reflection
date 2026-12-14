import LTF.TOP3.ExpiryAction

/-! The same action and membership can be restricted to the
admitted names. In particular, members of old ordinals that first
become visible in a later domain remain fixed by the old rows. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

variable (g : Graded P raw rank m) (p : Env.Finite P b)
include g p

theorem child (o : (slots g p).ok u y) (t : raw u x y) : (slots g p).ok u x := by
  obtain ⟨U,e⟩ := o
  obtain ⟨small,l,v,d⟩ := e.unpack
  have ox := g.context.rows.member v t
  rcases d with old|⟨E,c,base,rfl,a,f,q⟩
  · exact ⟨_,treeZero g p ox l (g.grades.base v t old)⟩
  have r := Row.zero T (le_trans base (le_of_lt (lt_trans (lt_succ_self _) small)))
  have hit := f.2 _ _ x r (Or.inr (T.atZero (le_of_lt small))) small
  rw [P.unit v] at hit
  obtain ⟨W,_,k⟩ := q _ _ (hit.mp t)
  rw [T.atZero (le_of_lt (lt_trans (lt_succ_self _) small))] at k
  exact ⟨W,Tree.raise g k (le_of_lt (lt_succ_self _)) small⟩

theorem restrictedRows : Rows (slots g p) raw where
  graph := g.context.rows.graph
  member := fun o t => child g p o t
  move := fun o w t => g.context.rows.move (oldOk g o) w t
  up := fun o l t => g.context.rows.up (oldOk g o) l t

theorem restrictedGrades : Grades (slots g p) raw rank m where
  graph := g.grades.graph
  bound := fun o => g.grades.bound (oldOk g o)
  stable := fun o w t => g.grades.stable (oldOk g o) w t
  down := fun o => g.grades.down (oldOk g o)
  base := fun o => g.grades.base (oldOk g o)

theorem restrictedLocal : Relative.Local (slots g p) where
  congr := fun o => g.context.localAct.congr (oldOk g o)

theorem restrictedPrior : Inherited (slots g p) raw := by
  intro u v x y j a w t r
  exact g.context.prior (oldOk g a) (oldOk g w) t r

theorem restrictedDown (a : (slots g p).ok u x) (w : (slots g p).ok u y)
    (l : le u v) (t : lt v s) : raw v x y → raw u x y :=
  g.context.descend (oldOk g a) (oldOk g w) l t

#print axioms restrictedRows
#print axioms restrictedPrior
end LTF.TOP3.Command.Heredity.Expiry

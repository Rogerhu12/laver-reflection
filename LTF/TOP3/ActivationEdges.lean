import LTF.TOP3.ActivationDomain

/-! The decoded row relation and the finite support of every
positive grade are expressed by ordinary arithmetic quantifiers. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def Edges (T : Table s t) (h b e : M) :=
  (∀ u x y, Dom s b e u y → Mem s b e u x y → Dom s b e u x) ∧
  (∀ u x y j v a c, Dom s b e u y → Row T h j → ActionAt T j u v →
    lt v s → Mem s b e u x y → act b e j x = a → act b e j y = c → Mem s b e v a c) ∧
  (∀ u v x y, Dom s b e u y → le u v → lt v s → Mem s b e u x y → Mem s b e v x y)

def Support (T : Table s t) (b e : M) :=
  (∀ u v x y j, Dom s b e u y → Dom s b e v y → Mem s b e v x y →
    Frozen T u j → act b e j x = x) ∧
  (∀ u v x y, Dom s b e u x → Dom s b e u y → le u v → lt v s →
    Mem s b e v x y → Mem s b e u x y) ∧
  (∀ u y r, Dom s b e u y → level s e y = r → lt (num 0) r →
    ∃ t, lt t u ∧ ∀ v x, Dom s b e v y → Mem s b e v x y → Dom s b e t x)

theorem Written.edges (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Edges T h b e := by
  refine ⟨?_,?_,?_⟩
  · intro u x y o f
    have oy := (a.dom p g).mp o
    exact (a.dom p g).mpr (g.rows.member oy ((a.mem p g oy).mp f))
  · rintro u x y j _ _ _ o row ⟨_,rfl⟩ l f rfl rfl
    have oy := (a.dom p g).mp o
    have test := (a.mem p g oy).mp f
    rw [a.move p (g.rows.member oy test) row l,a.move p oy row l]
    exact (a.mem p g (P.valid oy row l)).mpr (g.rows.move oy row l test)
  intro u v x y o l t f
  have oy := (a.dom p g).mp o
  exact (a.mem p g (P.extend oy l t)).mpr (g.rows.up oy l t ((a.mem p g oy).mp f))

theorem Written.support (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Support T b e := by
  refine ⟨?_,?_,?_⟩
  · intro u v x y j r t f z
    have vy := (a.dom p g).mp t
    have test := (a.mem p g vy).mp f
    have row := frozen_iff.mp z
    have eq := g.prior ((a.dom p g).mp r) vy test row
    have small := p.small (g.rows.member vy test)
    exact (a.value row.small small (by rw [eq]; exact small)).trans eq
  · intro u v x y r t l n f
    have oy := (a.dom p g).mp t
    exact (a.mem p g oy).mpr (g.descend ((a.dom p g).mp r) oy l n
      ((a.mem p g (P.extend oy l n)).mp f))
  rintro u y _ t rfl l
  have oy := (a.dom p g).mp t
  rw [a.levelAt p g oy] at l
  obtain ⟨v,k,r⟩ := g.support oy l
  refine ⟨v,k,?_⟩
  intro i x o f
  have ox := (a.dom p g).mp o
  exact (a.dom p g).mpr (r i x ox ((a.mem p g ox).mp f))

theorem decodedRows (a : Domain T h b e) (f : Edges T h b e) :
    Rows (slots a) (Mem s b e) where
  graph := dpMem (dt_const _) (dt_const _) (dt_var 0) (dt_var 1) (dt_var 2)
  member := fun o g => f.1 _ _ _ o g
  move := fun o w l g => f.2.1 _ _ _ _ _ _ _ o w ⟨w.small,rfl⟩ l g rfl rfl
  up := fun o l t g => f.2.2 _ _ _ _ o l t g

#print axioms decodedRows
end LTF.TOP3.Command.Heredity.Matrix

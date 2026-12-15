import LTF.TOP2.BranchHorizonProduce
import LTF.TOP3.MatrixPicked

/-!
# The refined relation on the actual matrix tape

The comparison starts one index above membership. The two queries,
their command addresses, and the full arithmetic Lines predicate are
precisely those of Age.Matrix.
-/
namespace LTF.TOP3.Command.Age.Matrix.Enriched
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


open Relative (Relation Scale Look spanSize spanLe)
open Relative.Horizon (Seed Ladder)
open Relative.Assembly (Reads Member)
open Env (At)
open Env.Binary (entry)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {F : Seed L P}
  {J : Ladder L E F (S K)} {p : Env.Finite P b} {X : M}
  {V₀ U₀ : M → Prop} {C : M → M}

structure Book (J : Ladder L E F (S K)) (U : M → M → Prop) : Prop where
  dp : Definable₂ U
  read : ∀ i, le i (S K) → Reads L (J.level i) (U i)

theorem book (f : J.Readable) : ∃ U, Book J U := by
  obtain ⟨U,d,q⟩ := f
  refine ⟨U,d,?_⟩
  intro i t a j x y l r
  exact q t l r

theorem atomDef {D : Chain T h H l X} {F' : Seed D.series P}
    {I : Ladder D.series E F' (S K)}
    (u : Book I U) (d b : M) :
    Definable₄ (fun c i z (_ : M) => atomAt D.series raw U d b c i z) := by
  unfold Definable₄ atomAt inspect entry Member addr LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply Env.dpAt
    | apply app₂ u.dp
    | apply E.dp
    | apply app₄ (coordDef D)
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem Book.keeps (p : Env.Finite P b) (f : Book J U) (c d : M) :
    Keeps L (Env.slots p d) K (spanSize (S K)) (num 0) (atomAt L raw U d b c) := by
  intro x y ox oy move a z path hit
  rw [add_zero] at path
  have lx := Stack.liveZero.mp ox
  have ly := Stack.liveZero.mp oy
  have l := Stack.pushZero.mp move
  have q := Scale.incLe lx
  have m := Scale.incLe ly
  have s₁ := le_trans lx (le_of_lt (lt_succ_self _))
  have s₂ := le_trans ly (le_of_lt (lt_succ_self _))
  rcases hit with eq|mem
  · refine .inl (inspectReduce p d c 0 (f.read _ q) (f.read _ m) (spanLe q)
      (spanLe (Scale.incLe l)) (le_of_lt J.high) ?_ path eq)
    intro C x y seen a b t
    exact J.restrict q (Scale.incLe l) seen a b t
  refine .inr (inspectReduce p d c 1 ((f.read _ s₁).member E) ((f.read _ s₂).member E)
    (spanLe s₁) (spanLe l) (le_of_lt J.high) ?_ path mem)
  intro C x y seen a b t
  exact J.restrictMem s₁ l seen a b t

variable {D : Chain T h H l X} {F' : Seed D.series P}
    {I : Ladder D.series E F' (S K)}

theorem Book.write (p : Env.Finite P b) (f : Book I U)
    (hi : le (add (spanSize (S K)) (S (S (Syntax.peak d)))) H) :
    ∃ B v, Lines D.series (Env.edit p d) (atomAt D.series raw U d b)
      K (spanSize (S K)) B v d :=
  make (access D (Env.liftFinite p d) (Env.editDef p d) (atomDef f d b))
    (Env.liftFinite p d) (fun c _ _ => f.keeps p c d) hi

#print axioms Book.write
end LTF.TOP3.Command.Age.Matrix.Enriched

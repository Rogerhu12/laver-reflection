import LTF.TOPNEAR.Carry

/-! The assignment at the new price sends the bound variable
to the unmoved counterexample. At every other variable it has
the moved label of an old parameter. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

def Inside (w : Site c.series (finite g p) d) (e y : M) :=
  ∀ i x, Lookup e i x → ∀ a, SlotAt w x a →
    presentIn p raw (w.point.col (num 0)) a y

theorem synchronize (cr : Pinned.Cross w o m r j)
    (old : Earlier w m z) (az : SlotAt w z y) (inside : Inside w e y)
    (lo : Fits e a) (edit : Pinned.alter (Env.edit (finite g p) d) a o y₀)
    (src : SlotAt w u x) (dst : SlotAt y₀ a x)
    (left : Change e i u f) (right : Change e i a e') :
    Sync w o y₀ f e' := by
  have fit := lo.raise dst.1
  have l := fit.change src.1 left
  have t := fit.change dst.1 right
  intro k b₁ b₂ s₁ s₂
  by_cases eq : k = i
  · subst k
    have u₁ := (readsAt w.point s₁.1 l left.1).mp s₁
    have u₂ := (readsAt y₀.point s₂.1 t right.1).mp s₂
    rw [Env.Good.unique w.point.valid u₁ src,Env.Good.unique y₀.point.valid u₂ dst]
    exact fullSelf g p (P.extend (oldOk g src.ok) (le_of_lt (rise cr))
      (o.point.front.bound (zero_le _)))
  obtain ⟨b₃,get⟩ := existsLookup e k
  have start : SlotAt w b₃ b₁ :=
    (readsAt w.point s₁.1 l (left.2 k eq b₃ get)).mp s₁
  have last : SlotAt y₀ b₃ b₂ :=
    (readsAt y₀.point s₂.1 t (right.2 k eq b₃ get)).mp s₂
  have carried := ((inMotion cr).carry start).other edit
    (fun h => lt_irrefl _ (h ▸ lo _ _ get : lt a a))
  rw [last.unique carried]
  exact representative cr old az (inside k _ get _ start)

#print axioms synchronize
end LTF.TOPJOIN.Near

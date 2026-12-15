import LTF.TOP3.HereditaryLayer
import LTF.TOP3.NameRaw
import LTF.TOP3.NameLogic

/-! The row returning from a new column to the old parameters fixes
even those members that have only just become legal. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

def Inherited (P : Slots T h M) (raw : M → M → M → Prop) :=
  ∀ ⦃u v x y j⦄, P.ok u y → P.ok v y → raw v x y → Row T u j → P.push j x = x

theorem inherited (p : Env.Finite P b) (r : Rows P raw) (d : M) (g : Inherited P raw) :
    Inherited (layer p d) (members p raw) := by
  intro u v x y j h hy m w
  change push p _ _ = _
  rcases h with a|⟨_,l,z,rfl,t⟩
  · have yes := (membersOld p (p.small a)).mp m
    have av := (old (d := d) p (p.small a)).mp hy
    have ax := r.member av yes
    rw [pushOld p (p.small ax),g a av yes w]
  have o := relativeMember p t l ((membersNew p).mp m)
  rw [pushOld p (p.small o),P.fixed o w]

def ground (s u x y : M) := Names.Ok s u x ∧ H6.Names.mem x y

theorem groundRows (T : Table s t) (pos : lt (num 0) h) :
    Rows (Names.slots T pos) (ground s) where
  graph := dp_and
    (app₂ (R := Names.Ok s) (Names.okDef T pos) (dt_var 0) (dt_var 1))
    (app₂ H6.FiniteGraph.memDef (dt_var 1) (dt_var 2))
  member _ m := m.1
  move := by
    intro u x y j a w b e
    exact ⟨(Names.slots T pos).valid e.1 w b,(Names.respects pos e.1 a w b).2.mp e.2⟩
  up := by
    intro u v x y _ l b e
    exact ⟨(Names.slots T pos).extend e.1 l b,e.2⟩

theorem groundInherited (T : Table s t) (pos : lt (num 0) h) :
    Inherited (Names.slots T pos) (ground s) := by
  intro u v x y j e _ a w
  exact Names.memberFixed (T := T) e a.2 w

#print axioms inherited
#print axioms groundInherited
end LTF.TOP3.Command.Heredity

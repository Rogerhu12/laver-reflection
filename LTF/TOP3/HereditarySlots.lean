import LTF.TOP3.HereditaryAction

/-! The activation threshold is a parameter of this one extension.
Old labels, acts on old labels, and their admission times are preserved. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

def ok (p : Env.Finite P b) (d u x : M) :=
  P.ok u x ∨ le d u ∧ lt u s ∧ ∃ a, x = add b a ∧ (Relative.slots p).ok u a

theorem okDef (p : Env.Finite P b) (d : M) : Definable₂ (ok p d) := by
  unfold Definable₂ ok le
  repeat' first
    | apply app₂ (Relative.finite p).dom
    | apply app₂ p.dom
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem old (p : Env.Finite P b) (l : lt x b) : ok p d u x ↔ P.ok u x := by
  refine ⟨?_,Or.inl⟩
  rintro (a|⟨_,_,z,e,_⟩)
  · exact a
  rw [e] at l
  exact (not_lt_of_le (le_add_right ..) l).elim

theorem fresh (p : Env.Finite P b) :
    ok p d u (add b x) ↔ le d u ∧ lt u s ∧ (Relative.slots p).ok u x := by
  constructor
  · rintro (a|⟨start,bound,z,e,g⟩)
    · exact (not_lt_of_le (le_add_right ..) (p.small a)).elim
    rw [add_left_cancel e]
    exact ⟨start,bound,g⟩
  exact fun h => .inr ⟨h.1,h.2.1,_,rfl,h.2.2⟩

noncomputable def layer (p : Env.Finite P b) (d : M) : Slots T h M where
  ok := ok p d
  push := push p
  extend := by
    rintro u v x (a|⟨i,_,y,rfl,g⟩) l m
    · exact .inl (P.extend a l m)
    exact .inr ⟨le_trans i l,m,_,rfl,(Relative.slots p).extend g l m⟩
  valid := by
    rintro u x j (a|⟨i,m,y,rfl,g⟩) r z
    · rw [pushOld p (p.small a)]
      exact .inl (P.valid a r z)
    rw [pushNew]
    exact .inr ⟨le_trans i (T.act_ge (le_of_lt m) j),z,_,rfl,
      (Relative.slots p).valid g r z⟩
  unit := by
    rintro u x (a|⟨_,_,y,rfl,g⟩)
    · rw [pushOld p (p.small a),P.unit a]
    rw [pushNew,(Relative.slots p).unit g]
  mul := by
    rintro u x j q k (a|⟨_,_,y,rfl,g⟩) r z c m
    · have n := m
      rw [c.action] at n
      have l := lt_of_le_of_lt (T.act_ge (T.action_bound q u) j) n
      rw [pushOld p (p.small a),pushOld p (p.small (P.valid a z l)),
        pushOld p (p.small a),P.mul a r z c m]
    rw [pushNew,pushNew,pushNew,(Relative.slots p).mul g r z c m]
  fixed := by
    rintro u x j (a|⟨_,_,y,rfl,g⟩) z
    · rw [pushOld p (p.small a),P.fixed a z]
    rw [pushNew,(Relative.slots p).fixed g z]

def after (s b : M) := add b (pair s (Env.bound (pow (num 2) s) b))

theorem finite (p : Env.Finite P b) (d : M) : Env.Finite (layer p d) (after s b) := by
  refine ⟨?_,okDef p d,pushDef p⟩
  rintro u x (a|⟨_,_,y,rfl,g⟩)
  · exact lt_of_lt_of_le (p.small a) (le_add_right ..)
  exact add_lt_add_left ((Relative.finite p).small g) b

theorem localLayer (p : Env.Finite P b) (d : M) (g : Relative.Local P) :
    Relative.Local (layer p d) := by
  constructor
  rintro u x j k (a|⟨_,_,y,rfl,t⟩) w v m eq
  · change push p _ _ = push p _ _
    rw [pushOld p (p.small a),pushOld p (p.small a),g.congr a w v m eq]
  change push p _ _ = push p _ _
  rw [pushNew,pushNew,(Relative.localSlots p).congr t w v m eq]

#print axioms finite
#print axioms localLayer
end LTF.TOP3.Command.Heredity

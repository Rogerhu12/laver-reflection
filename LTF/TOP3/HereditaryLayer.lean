import LTF.TOP3.HereditarySlots

/-! The extension adds rows whose entries are old labels. The raw
test for an old right argument is unchanged on every input. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

def members (p : Env.Finite P b) (raw : M → M → M → Prop) (u x y : M) :=
  (lt y b ∧ raw u x y) ∨ ∃ z, y = add b z ∧ Relative.mem p z x

theorem membersOld (p : Env.Finite P b) (l : lt y b) :
    members p raw u x y ↔ raw u x y := by
  refine ⟨?_,fun g => .inl ⟨l,g⟩⟩
  rintro (a|⟨_,e,_⟩)
  · exact a.2
  rw [e] at l
  exact (not_lt_of_le (le_add_right ..) l).elim

theorem membersNew (p : Env.Finite P b) :
    members p raw u x (add b y) ↔ Relative.mem p y x := by
  refine ⟨?_,fun g => .inr ⟨_,rfl,g⟩⟩
  rintro (a|⟨_,e,t⟩)
  · exact (not_lt_of_le (le_add_right ..) a.1).elim
  rw [add_left_cancel e]
  exact t

theorem memberOld (p : Env.Finite P b) (r : Rows P raw)
    (a : (layer p d).ok u y) (m : members p raw u x y) : P.ok u x := by
  rcases a with g|⟨_,l,z,rfl,c⟩
  · exact r.member g ((membersOld p (p.small g)).mp m)
  exact relativeMember p c l ((membersNew p).mp m)

theorem rows (p : Env.Finite P b) (d : M) (r : Rows P raw) :
    Rows (layer p d) (members p raw) where
  graph := by
    unfold Definable₄ members
    repeat' first
      | apply r.dp
      | apply app₂ (Relative.memDef p)
      | apply dp_or
      | apply dp_and
      | apply dp_ex
      | apply dp_lt
      | apply dp_eq
      | apply dt_add
      | apply dt_const
      | apply dt_var
  member g m := .inl (memberOld p r g m)
  move := by
    intro u x y j g w f m
    have ax := memberOld p r g m
    change members p raw _ (push p j x) (push p j y)
    rw [pushOld p (p.small ax)]
    rcases g with a|⟨_,_,z,rfl,c⟩
    · rw [pushOld p (p.small a),membersOld p (p.small (P.valid a w f))]
      exact r.move a w f ((membersOld p (p.small a)).mp m)
    rw [pushNew,membersNew]
    exact relativeMove p c w f ((membersNew p).mp m)
  up := by
    rintro u v x y (a|⟨_,_,z,rfl,c⟩) l f m
    · rw [membersOld p (p.small a)] at m ⊢
      exact r.up a l f m
    rw [membersNew p] at m ⊢
    exact m

#print axioms rows
end LTF.TOP3.Command.Heredity

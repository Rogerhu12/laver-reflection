import LTF.TOP3.RelativeChange
import LTF.TOP3.OrbitCoordinate

/-! Definability of a change of comparison along the unshortened
trial. Both ends use the same trial row. The read law below will
also be used on columns active only through the requested index. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

def Readable (J : Tower L R g m) :=
  ∃ B : M → M → M → M → Prop, Definable₄ B ∧
    ∀ {k i j x y}, le k m → Active L P (add k k) i j x → Active L P (add k k) i j y →
      (B k i j (pair x y) ↔ (J.level k).holds (x,y) (image T j (L.col i)))

def checkedAt (J : Tower L R g m) (i k n : M) :=
  ∀ a j x y, Active L P H a j x → Active L P H a j y →
    Active L P H (add a n) j x → Active L P H (add a n) j y →
    le (g x) k → le (g y) k →
    (J.level i).holds (x,y) (image T j (L.col a)) →
    (J.level k).holds (x,y) (image T j (L.col (add a n)))

theorem checked_iff (J : Tower L R g m) :
    J.Switch i k n ↔ J.checkedAt i k n := by
  constructor
  · intro s a j x y ax ay bx by' l r t
    have e : Trace L n (image T j (L.col a)) (image T j (L.col (add a n))) :=
      ⟨ax.front (le_refl _),bx.front (le_refl _),a,j,ax.2.1,bx.1,rfl,rfl⟩
    exact s e ax.2.2.2 ay.2.2.2 l r t
  intro c C D x y e a b u v p
  have o := e.keep a
  have t := e.keep b
  have s := e.start.top
  have z := e.stop.top
  obtain ⟨time,row,valid,limit,rfl,rfl⟩ := e.source
  have initial := le_trans (le_add_right _ _) limit
  exact c time row x y ⟨initial,valid,s,a⟩ ⟨initial,valid,s,b⟩ ⟨limit,valid,z,o⟩ ⟨limit,valid,z,t⟩ u v p

def check (L : Series T h H l) (P : Slots T h M) (g : M → M)
    (B : M → M → M → M → Prop) (i k n : M) :=
  ∀ a j x y, Active L P H a j x → Active L P H a j y →
    Active L P H (add a n) j x → Active L P H (add a n) j y →
    le (g x) k → le (g y) k →
    B i a j (pair x y) → B k (add a n) j (pair x y)

variable {X : M} {B : M → M → M → M → Prop}

theorem checkDef (c : Chain T h H l X) (p : Env.Finite P b) (a : Grades P raw g m)
    (db : Definable₄ B) :
    Definable₄ (fun i k n (_ : M) => check c.series P g B i k n) := by
  have less : Definable₂ (fun x k => le (g x) k) := by
    have t : (fun x k => le (g x) k) = (fun x k => ∃ z, g x = z ∧ le z k) := by
      funext x k
      exact propext ⟨fun p => ⟨_,rfl,p⟩,fun ⟨_,rfl,p⟩ => p⟩
    rw [t]
    unfold Definable₂ le
    repeat' first
      | apply app₂ (R := fun x z => g x = z) a.graph
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_eq
      | apply dp_lt
      | apply dt_var
  unfold Definable₄ check
  repeat' first
    | apply app₄ (activeDef c p)
    | apply app₄ db
    | apply app₂ (R := fun x k => le (g x) k) less
    | apply dp_all
    | apply dp_imp
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem via (J : Tower L R g m)
    (f : ∀ {k i j x y}, le k m → Active L P (add k k) i j x → Active L P (add k k) i j y →
      (B k i j (pair x y) ↔ (J.level k).holds (x,y) (image T j (L.col i))))
    (d : le i m) (r : le k m) : J.Switch i k n ↔ check L P g B i k n := by
  rw [J.checked_iff]
  have ii := J.low d
  have kk := J.low r
  constructor
  · intro s a j x y ax ay bx by' l w t
    exact (f r (bx.cut (le_refl _) kk) (by'.cut (le_refl _) kk)).mpr
      (s a j x y ax ay bx by' l w
        ((f d (ax.cut (le_refl _) ii) (ay.cut (le_refl _) ii)).mp t))
  intro s a j x y ax ay bx by' l w t
  exact (f r (bx.cut (le_refl _) kk) (by'.cut (le_refl _) kk)).mp
    (s a j x y ax ay bx by' l w
      ((f d (ax.cut (le_refl _) ii) (ay.cut (le_refl _) ii)).mpr t))

#print axioms checkDef
#print axioms via
end Tower
end LTF.TOP3.Command.Relative

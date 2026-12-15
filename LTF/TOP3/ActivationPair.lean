import LTF.TOP3.ActivationStep

/-! A pair can have arbitrary entries already visible at the present
height. Its members after each later move are exactly the two images. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}

def couple (P : Slots T h M) (u x y j z : M) :=
  Row T h j ∧ lt (T.action j u) s ∧ (P.push j x = z ∨ P.push j y = z)

theorem coupleDef (p : Env.Finite P b) (u x y : M) :
    Definable₂ (couple P u x y) := by
  have eq : couple P u x y = fun j z => Row T h j ∧
      (∃ v, ActionAt T j u v ∧ lt v s) ∧ (P.push j x = z ∨ P.push j y = z) := by
    funext j z
    apply propext
    exact ⟨fun ⟨r,m,a⟩ => ⟨r,⟨_,⟨r.small,rfl⟩,m⟩,a⟩,
      fun ⟨r,⟨_,⟨_,rfl⟩,m⟩,a⟩ => ⟨r,m,a⟩⟩
  rw [eq]
  unfold Definable₂
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem pairFamily (p : Env.Finite P b) (z : Relative.Local P)
    (a : P.ok u x) (w : P.ok u y) :
    Relative.Family P u (couple P u x y) where
  defin := coupleDef p _ _ _
  small := by
    rintro j v ⟨r,l,rfl|rfl⟩
    · exact ⟨r,l,P.valid a r l⟩
    · exact ⟨r,l,P.valid w r l⟩
  congr := by
    rintro j k v r t e ⟨_,l,m⟩
    rw [z.congr a r t l e,z.congr w r t l e] at m
    exact ⟨t,by rw [← e _ (le_refl _)]; exact l,m⟩
  move := by
    rintro j q k v row c l ⟨r,_,e⟩
    refine ⟨c.row row r,l,?_⟩
    rcases e with rfl|rfl
    · exact .inl (P.mul a row r c l).symm
    · exact .inr (P.mul w row r c l).symm

theorem Activated.pair (p : Env.Finite P b) (f : Activated P raw rank s)
    (hi : le h u) (lo : lt (S u) s) (a : P.ok u x) (w : P.ok u y) :
    ∃ z, P.ok (S u) z ∧ ∀ j v r, Row T h j → le (T.action j (S u)) v → lt v s →
      (raw v r (P.push j z) ↔ P.push j x = r ∨ P.push j y = r) := by
  have bnd : ∀ j v, couple P u x y j v → le (rank v) u := by
    rintro j v ⟨r,l,rfl|rfl⟩
    · rw [f.grades.stable a r l]
      exact (f.initial a).2
    rw [f.grades.stable w r l]
    exact (f.initial w).2
  obtain ⟨z,c,e⟩ := f.cover _ (f.initial a).1 hi lo _ (pairFamily p f.localAct a w) bnd
  refine ⟨_,c,?_⟩
  intro j v r row k m
  have t := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self u))) (lt_of_le_of_lt k m)
  exact (e _ _ _ row k m).trans ⟨fun g => g.2.2,fun g => ⟨row,t,g⟩⟩

#print axioms Activated.pair
end LTF.TOP3.Command.Heredity

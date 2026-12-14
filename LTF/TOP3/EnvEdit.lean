import LTF.TOP3.EnvSlots

/-! One variable can be updated at every internal index below d.
No default value is used for a name above the tape bound. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
  {T : Table s t} {P : Slots T h M}
  {d b e f i j k u v x y z : M}

def Off (d b i e f : M) := ∀ j, j ≠ i → ∀ x, At d b e j x ↔ At d b f j x

theorem Off.symm (r : Off d b i e f) : Off d b i f e :=
  fun j n x => (r j n x).symm

theorem Off.trans (a : Off d b i e f) (g : Off d b i f v) : Off d b i e v :=
  fun j n x => (a j n x).trans (g j n x)

theorem Off.act (p : Finite P b) (r : Off d b i e f) (j : M) :
    Off d b i (Env.act p d j e) (Env.act p d j f) := by
  intro k n x
  rw [(acts p d j e).2,(acts p d j f).2]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun z => and_congr (r k n z) Iff.rfl))

noncomputable def edit (p : Finite P b) (d : M) : Edit (slots p d) where
  alter := Off d b
  refl := fun _ _ _ _ _ => Iff.rfl
  move := fun _ _ a _ _ => Off.act p a _

omit [IsPA M] in
private theorem offFalse {n : Nat} : DP (n := n) (M := M) (fun _ => False) := by
  refine ⟨[],fun _ _ => ⟨.neg (.eq (.num 0) (.num 0)),fun _ => ?_⟩⟩
  exact ⟨fun h => h rfl,False.elim⟩

omit [IsPA M] in
theorem dpOff {n : Nat} {i e f : (Fin n → M) → M}
    (hi : DT i) (he : DT e) (hf : DT f) :
    DP (fun a => Off d b (i a) (e a) (f a)) := by
  have h : Definable₄ (fun i e f (_ : M) => Off d b i e f) := by
    unfold Definable₄ Off
    repeat' first
      | apply dpAt
      | apply dp_all
      | apply offFalse
      | apply dp_imp
      | apply dp_iff
      | apply dp_not
      | apply dp_eq
      | apply dt_var
  exact app₄ (R := fun k a x (_ : M) => Off d b k a x)
    (f := i) (g := e) (h := f) (l := fun _ => num 0) h hi he hf (dt_const (num 0))

theorem editDef (p : Finite P b) (d : M) : Addressable (edit p d) :=
  dpOff (dt_var 0) (dt_var 1) (dt_var 2)

theorem install (p : Finite P b) (a : Good P d b u e) (l : lt i d) (q : P.ok u x) :
    ∃ f, Good P d b u f ∧ Off d b i e f ∧ At d b f i x := by
  let R := fun j y => (j = i ∧ y = x) ∨ (j ≠ i ∧ At d b e j y)
  have dp : Definable₂ R := by
    unfold Definable₂ R
    repeat' first
      | apply dpAt
      | apply dp_or
      | apply dp_and
      | apply dp_not
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  obtain ⟨f,v,_,r⟩ := graph dp d b
  have atI : At d b f i x := (r _ _).mpr ⟨l,p.small q,.inl ⟨rfl,rfl⟩⟩
  have w : Off d b i e f := by
    intro j n y
    rw [r]
    exact ⟨fun z => ⟨z.1,z.2.1,.inr ⟨n,z⟩⟩,
      fun z => (z.2.2.resolve_left (fun g => n g.1)).2⟩
  have one (y : M) (m : At d b f i y) : y = x :=
    (((r _ _).mp m).2.2.resolve_right (fun n => n.1 rfl)).2
  refine ⟨f,⟨v,?_,?_⟩,w,atI⟩
  · intro j jlow
    by_cases n : j = i
    · subst j
      exact ⟨x,atI⟩
    obtain ⟨y,g⟩ := a.get jlow
    exact ⟨y,(w j n y).mp g⟩
  · intro j y k
    by_cases n : j = i
    · subst j
      rw [one y k]
      exact ⟨q,fun z g => (one z g).symm⟩
    have t := (w j n y).mpr k
    exact ⟨a.ok t,fun z g => a.unique t ((w j n z).mpr g)⟩

#print axioms editDef
#print axioms install
end LTF.TOP3.Command.Env

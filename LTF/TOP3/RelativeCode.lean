import LTF.TOP3.RelativeShift

/-! The graph of a family is stored once, using the least code on
the rectangle of legal rows and labels. The support is kept separately. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

abbrev Read (s b c : M) := Env.At (pow (num 2) s) b c

def Code (s b U a : M) (A : M → M → Prop) :=
  ∃ c, a = pair U c ∧ Env.Normal (pow (num 2) s) b c ∧ Read s b c = A

theorem Code.unique (p : Code s b U a A) (q : Code s b U d A) : a = d := by
  obtain ⟨r,rfl,g,e⟩ := p
  obtain ⟨k,rfl,f,l⟩ := q
  have t : Env.Same (pow (num 2) s) b r k :=
    fun i x => by change Read s b r i x ↔ Read s b k i x; rw [e,l]
  rw [g.unique f t]

theorem Code.size (p : Code s b U a A) (e : lt U s) :
    lt a (pair s (Env.bound (pow (num 2) s) b)) := by
  obtain ⟨r,rfl,g,_⟩ := p
  exact pair_lt_pair e g.small

theorem Family.code (p : Env.Finite P b) (f : Family P U A) :
    ∃ a, Code s b U a A := by
  obtain ⟨c,n,_,g⟩ := Env.graph f.defin (pow (num 2) s) b
  refine ⟨pair U c,c,rfl,n,?_⟩
  funext j x
  apply propext
  exact (g j x).trans ⟨fun h => h.2.2,fun h =>
    ⟨(f.small h).1.small,p.small (f.small h).2.2,h⟩⟩

def mem (_ : Env.Finite P b) (a x : M) :=
  ∃ U c, a = pair U c ∧ Read s b c (num 0) x

theorem Code.atZero (p : Env.Finite P b) (g : Code s b U a A) :
    mem p a x ↔ A (num 0) x := by
  obtain ⟨r,rfl,_,rfl⟩ := g
  constructor
  · rintro ⟨_,c,e,f⟩
    rwa [(pair_inj e).2]
  exact fun h => ⟨_,_,rfl,h⟩

theorem memDef (p : Env.Finite P b) : Definable₂ (mem p) := by
  unfold Definable₂ mem Read
  repeat' first
    | apply Env.dpAt
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem dpChainRow {n : Nat} {f g l : (Fin n → M) → M}
    (a : DT f) (d : DT g) (c : DT l) :
    DP (fun e => ChainRow T h (f e) (g e) (l e)) :=
  app₄ (R := fun j q k (_ : M) => ChainRow T h j q k) (chainDef T h) a d c c

def Plan (T : Table s t) (h b q a y : M) :=
  ∃ U c v, a = pair U c ∧ ActionAt T q U v ∧
    Code s b v y (shifted T h (Read s b c) q)

theorem Plan.unique (p : Plan T h b q a y) (g : Plan T h b q a z) : y = z := by
  obtain ⟨U,c,_,rfl,⟨_,rfl⟩,e⟩ := p
  obtain ⟨_,_,_,f,⟨_,rfl⟩,k⟩ := g
  obtain ⟨rfl,rfl⟩ := pair_inj f
  exact e.unique k

theorem planDef (T : Table s t) (h b : M) :
    Definable₄ (fun q a y (_ : M) => Plan T h b q a y) := by
  have eq (q a y : M) : Plan T h b q a y ↔
      ∃ U c v, a = pair U c ∧ ActionAt T q U v ∧
        ∃ d, y = pair v d ∧ Env.Normal (pow (num 2) s) b d ∧
          ∀ j x, Read s b d j x ↔ shifted T h (Read s b c) q j x := by
    constructor
    · rintro ⟨U,c,v,e,z,d,m,n,g⟩
      exact ⟨U,c,v,e,z,d,m,n,fun j x => by rw [g]⟩
    rintro ⟨U,c,v,e,z,d,m,n,g⟩
    exact ⟨U,c,v,e,z,d,m,n,funext fun j => funext fun x => propext (g j x)⟩
  unfold Definable₄
  simp only [eq]
  unfold Read shifted
  repeat' first
    | apply app₁ (Env.normalDef (pow (num 2) s) b)
    | apply Env.dpAt
    | apply dpActionAt
    | apply dpChainRow
    | apply dp_ex
    | apply dp_and
    | apply dp_all
    | apply dp_iff
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const


#print axioms planDef
end LTF.TOP3.Command.Relative

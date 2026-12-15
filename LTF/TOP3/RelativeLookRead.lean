import LTF.TOP3.RelativeMatch
import LTF.TOP3.RelativeAddress

/-! The rank-zero discrepancy and its rejection are readable on
the same address space as every subsequent binary comparison. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

namespace Look
variable (A : Look P raw)

variable {d : Nat} {f g a : (Fin d → M) → M} {X : M}

theorem dpTest (p : DT f) (q : DT g) (r : DT a) :
    DP (fun e => A.test (f e) (g e) (a e)) :=
  app₄ (R := fun u x n (_ : M) => A.test u x n)
    (f := f) (g := g) (h := a) (l := a) A.graph p q r r

theorem absentDef (p : Env.Finite P b) :
    Definable₄ (fun u x n (_ : M) => A.absent u x n) := by
  have e : (fun u x n (_ : M) => A.absent u x n) =
      (fun u x n (_ : M) => ∀ j v y, Row T h j → ActionAt T j u v →
        lt v s → P.push j x = y → ¬ A.test v y n) := by
    funext u x n z
    apply propext
    constructor
    · rintro q j v y w ⟨_,rfl⟩ k rfl
      exact q j w k
    exact fun t j w l => t _ _ _ w ⟨w.small,rfl⟩ l rfl
  rw [e]
  unfold Definable₄
  repeat' first
    | apply A.dpTest
    | apply p.dpPush
    | apply dpActionAt
    | apply dpRow
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem dpAbsent (p : Env.Finite P b) (x : DT f) (y : DT g) (z : DT a) :
    DP (fun e => A.absent (f e) (g e) (a e)) :=
  app₄ (R := fun u x n (_ : M) => A.absent u x n)
    (f := f) (g := g) (h := a) (l := a) (A.absentDef p) x y z z

def bits (A : Look P raw) (L : Series T h H l) (z : M) :=
  ∃ i j x y u, z = addr i j (pair x y) ∧ Coord L i j (num 0) u ∧
    (A.gap u x y ∨ A.gap u y x)

theorem bitsDef (c : Chain T h H l X) (p : Env.Finite P b) :
    Definable (A.bits c.series) := by
  unfold Definable bits gap addr
  repeat' first
    | apply app₄ (coordDef c)
    | apply app₂ fitsDef
    | apply A.dpTest
    | apply A.dpAbsent p
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem read (L : Series T h H l) : Assembly.Reads L A.diff (A.bits L) := by
  intro i j x y a b
  constructor
  · rintro ⟨_,_,_,_,u,e,d,t⟩
    obtain ⟨rfl,rfl,f⟩ := addr_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    obtain ⟨_,rfl⟩ := d
    exact t
  exact fun t => ⟨_,_,_,_,_,rfl,⟨a.2.1.small,rfl⟩,t⟩

#print axioms bitsDef
#print axioms read
end Look
end LTF.TOP3.Command.Relative

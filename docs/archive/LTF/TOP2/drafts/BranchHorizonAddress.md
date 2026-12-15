import LTF.TOP2.BranchHorizonMatch
import LTF.TOP3.RelativeProduce

/-!
# Arithmetic addresses for paths ending at an unbounded label

An address supplies both coordinates required by the last test.
The path length remains a free PA parameter until after comparison.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
open Names (Ok Fits fits_iff ordFits beta)
open LTF.H6.Names (ord comparable mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j i n N m r u v a b x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {rank : M → M}

open Assembly (box Reads Difference)
variable {X : M}

def longAt (P : Slots T h M) (A : Look P raw) (u v x : M) :=
  ∀ j w z y, Row T h j → ActionAt T j u w → ActionAt T j v z →
    lt z s → P.push j x = y → ¬ Deficit A w y

theorem longDef (p : Env.Finite P b) (A : Look P raw) :
    Definable₄ (fun u v x (_ : M) => longAt P A u v x) := by
  unfold Definable₄ longAt
  repeat' first
    | apply app₂ (deficitDef p A)
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply dp_all
    | apply dp_imp
    | apply dp_not
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem dpLong (p : Env.Finite P b) (A : Look P raw)
    {e : Nat} {f g a : (Fin e → M) → M}
    (l : DT f) (q : DT g) (t : DT a) :
    DP (fun z => longAt P A (f z) (g z) (a z)) :=
  app₄ (R := fun u v x (_ : M) => longAt P A u v x)
    (f := f) (g := g) (h := a) (l := a) (longDef p A) l q t t

def passage (L : Series T h H l) (A : Look P raw) (n z : M) :=
  ∃ i j x y u v, z = addr i j (pair x y) ∧
    Coord L i j (num 0) u ∧ Coord L i j (S (num 0)) v ∧
    route raw u (longAt P A u v) y n

theorem passageDef (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (A : Look P raw) : Definable₂ (passage c.series A) := by
  unfold Definable₂ passage addr route checks S
  repeat' first
    | apply app₄ (coordDef c)
    | apply dpLong p A
    | apply R.dp
    | apply dp_mark
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

variable (p : Env.Finite P b) (R : Rows P raw)
  (base : Original P raw rank) (support : Look.Support P raw rank)
  (down : Down P raw) (A : Look P raw)


theorem longEq (C : M → M) : longAt P A (C (num 0)) (C (S (num 0))) =
    fun x => (large base support down A).holds x C := by
  funext x
  apply propext
  constructor
  · exact fun e j w l => e j _ _ _ w ⟨w.small,rfl⟩ ⟨w.small,rfl⟩ l rfl
  rintro e j _ _ _ row ⟨_,rfl⟩ ⟨_,rfl⟩ lim rfl
  exact e j row lim

theorem passageAt (C : M → M) :
    route raw (C (num 0)) (longAt P A (C (num 0)) (C (S (num 0)))) y n ↔
      (inspect p R base support down A n).holds y C := by
  rw [longEq base support down A] <;> rfl

theorem passageRead (L : Series T h H l) (n : M) :
    Reads L (second (inspect p R base support down A n)) (passage L A n) := by
  intro i j x y a b
  refine Iff.trans ?_ (passageAt p R base support down A
    (y := y) (n := n) (image T j (L.col i)))
  constructor
  · rintro ⟨_,_,_,_,_,_,e,d,f,t⟩
    obtain ⟨rfl,rfl,q⟩ := addr_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj q
    obtain ⟨_,rfl⟩ := d
    obtain ⟨_,rfl⟩ := f
    exact t
  exact fun t => ⟨_,_,_,_,_,_,rfl,⟨a.2.1.small,rfl⟩,⟨a.2.1.small,rfl⟩,t⟩

#print axioms passageDef
#print axioms passageRead
end LTF.TOP3.Command.Relative.Horizon


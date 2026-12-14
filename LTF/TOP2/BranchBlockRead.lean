import LTF.TOP2.BranchBlockStep

/-!
# Internal induction using the actual comparison table

The induction statement ranges over the partially unsaturated
addresses, including those not active at the full height.
-/
namespace LTF.TOP3.Command.Relative.Block
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
open Names (Ok Fits fits_iff ordFits)
open LTF.H6.Names (ord comparable mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j i n N m r u a b x y z X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C : M → M}
  {raw : M → M → M → Prop} {rank : M → M} {R : Rows P raw}
  {A : Look P raw} {Q : Relation P r}
variable {U : M → M → Prop}

def Uniform (L : Series T h H l) (P : Slots T h M) (U : M → M → Prop) (n : M) :=
  ∀ i j x u a b, Active L P (spanSize n) i j x → Coord L i j (num 0) u →
    Fits u a → Fits u b → le n a → le n b →
      (U n (addr i j (pair x (term a))) ↔ U n (addr i j (pair x (term b))))

theorem uniformDef (c : Chain T h H l X) (f : Env.Finite P m) (d : Definable₂ U) :
    Definable (fun n => le n N → Uniform c.series P U n) := by
  unfold Definable Uniform le spanSize addr term ord S
  repeat' first
    | apply app₄ (activeDef c f)
    | apply app₄ (coordDef c)
    | apply app₂ Names.fitsDef
    | apply app₂ d
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

variable (base : Original P raw rank) (p : lt (num 1) h)
include base p

theorem uniformAt (J : Scale L R A N) (lo : le n N)
    (code : ∀ {i j x y}, Active L P (spanSize n) i j x →
      Active L P (spanSize n) i j y →
      (U n (addr i j (pair x y)) ↔ (J.level n).holds (x,y) (image T j (L.col i)))) :
    Uniform L P U n ↔ Constant L n (J.level n) := by
  have read {i j x a : M} (u : Active L P (spanSize n) i j x)
      (t : Fits (T.action j (L.col i (num 0))) a) :=
    code u ⟨u.1,u.2.1,u.2.2.1,(base.first.mpr (visible p (u.front (J.low lo)) t)).1⟩
  constructor
  · intro ok C x a b hi seen ox v t h k
    obtain ⟨i,j,l,row,rfl,sm⟩ := seen
    have u : Active L P (spanSize n) i j x := ⟨l,row,sm,ox⟩
    exact (read u v).symm.trans
      ((ok i j x _ a b u ⟨row.small,rfl⟩ v t h k).trans (read u t))
  rintro ok i j x _ a b u ⟨_,rfl⟩ v t h k
  have seen : Seen L (spanSize n) (image T j (L.col i)) := ⟨i,j,u.1,u.2.1,rfl,u.2.2.1⟩
  exact (read u v).trans
    ((ok (J.low lo) seen u.2.2.2 v t h k).trans (read u t).symm)

variable {c : Chain T h H l X} {J : Scale c.series R A N}

theorem allLevels (f : Env.Finite P m) (coded : J.Readable) (lo : le n N) :
    Constant c.series n (J.level n) := by
  obtain ⟨U,d,table⟩ := coded
  have bridge (i : M) (low : le i N) :=
    uniformAt (U := U) base p J low (fun a b => table low a b)
  apply (bridge n lo).mp
  suffices le n N → Uniform c.series P U n from this lo
  apply strong_induction_on n (uniformDef c f d)
  intro i ih q
  apply (bridge i q).mpr
  apply nextLevel base p J q
  intro j e
  have l := le_trans (le_of_lt e) q
  intro C x a b hi seen ox v t g k
  exact (bridge j l).mp (ih j e l) hi seen ox v t g k

theorem loop (f : Env.Finite P m) (coded : J.Readable)
    (lo : le n N) (seen : Seen c.series (spanSize n) C)
    (v : Fits (C (num 0)) a) (l : lt n a) :
    (J.mem n).holds (term a,term a) C := by
  have hi := J.low lo
  have front := seen.front hi
  have u : Fits (C (num 0)) n := fits_iff.mpr (lt_trans l (fits_iff.mp v))
  have ok := visible p front v
  have o := (base.first.mpr ok).1
  refine ⟨term n,(base.entry ok _).mpr ⟨visible p front u,comparable.mpr (.inr ⟨rfl,l⟩)⟩,?_⟩
  exact (allLevels base p f coded lo hi seen o v u (le_of_lt l) (le_refl _)).mp (J.refl lo seen o)

#print axioms allLevels
#print axioms loop
end LTF.TOP3.Command.Relative.Block

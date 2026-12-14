import LTF.TOP3.LookSame
import LTF.TOP3.RelativeAgreement

/-! State the replacement invariant over the actual bit-table
addresses, so it can be used for induction inside the PA model. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}
open Relative (Seen Scale spanSize spanStep spanStart)
variable {H L N : M} {Srs : Series T h H L}

variable {X : M} {U : M → M → Prop}

def respectsAt (g : Graded P raw rank m) (p : Env.Finite P b)
    (Srs : Series T h H L) (U : M → M → Prop) (i : M) :=
  ∀ a j u x y z t, le a L → Row T h j → Coord Srs a j (num 0) u →
    Active Srs (slots g p) (spanSize i) a j x → Linked g p u x y → Linked g p u z t →
    (U i (addr a j (pair x z)) ↔ U i (addr a j (pair y t)))

theorem respectsDef (g : Graded P raw rank m) (p : Env.Finite P b)
    (c : Chain T h H L X) (a : Definable₂ U) :
    Definable (fun i => le i N → respectsAt g p c.series U i) := by
  unfold Definable respectsAt spanSize addr le S
  repeat' first
    | apply app₄ (activeDef c (finite g p))
    | apply app₄ (coordDef c)
    | apply (linkedDef g p).dp
    | apply app₂ a
    | apply dpRow
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

variable {R : Rows (slots g p) raw} {K : Look (slots g p) raw}

theorem respectsIff (J : Scale Srs R K N) (lo : le n N)
    (code : ∀ {a j x y}, Active Srs (slots g p) (spanSize n) a j x →
      Active Srs (slots g p) (spanSize n) a j y →
      (U n (addr a j (pair x y)) ↔ (J.level n).holds (x,y) (image T j (Srs.col a)))) :
    respectsAt g p Srs U n ↔ Agrees g p Srs (J.level n) := by
  constructor
  · intro ok C x y i k hi seen e a
    obtain ⟨l,j,lw,row,rfl,sm⟩ := seen
    have act {z : M} (o : (slots g p).ok (T.action j (Srs.col l (num 0))) z) :
        Active Srs (slots g p) (spanSize n) l j z := ⟨lw,row,sm,o⟩
    exact (code (act e.left) (act a.left)).symm.trans
      ((ok _ _ _ _ _ _ _ lw row ⟨row.small,rfl⟩ (act e.left) e a).trans
        (code (act e.right) (act a.right)))
  rintro yes a j _ x y z t l row ⟨_,rfl⟩ f e k
  have act {v : M} (o : (slots g p).ok (T.action j (Srs.col a (num 0))) v) :
      Active Srs (slots g p) (spanSize n) a j v := ⟨l,row,f.2.2.1,o⟩
  have seen : Seen Srs (spanSize n) (image T j (Srs.col a)) := ⟨a,j,l,row,rfl,f.2.2.1⟩
  exact (code f (act k.left)).trans
    ((yes (J.low lo) seen e k).trans (code (act e.right) (act k.right)).symm)

#print axioms respectsIff
end LTF.TOP3.Command.Heredity.Expiry

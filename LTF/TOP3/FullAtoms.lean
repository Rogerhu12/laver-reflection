import LTF.TOP3.FullLaws
import LTF.TOP3.RelativeLoad

/-! Read the matching relation and membership up to a matching
representative at coordinate zero. One more coordinate is available
for a rejection. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


def agrees (g : Graded P raw rank m) (p : Env.Finite P b) :
    Relation (slots g p) (S (num 0)) where
  holds a C := Full p raw (C (num 0)) a.1 a.2
  move := fun f _ w k t => Full.act g t w ((f.map k).bound (zero_le _))
  raise := by
    intro C D a f z _ e n q
    rw [← e _ (zero_lt_succ _)]
    exact q

abbrev contains (g : Graded P raw rank m) (p : Env.Finite P b) :=
  through (restrictedRows g p) (agrees g p)

variable {L : Series T h H l}

def observed (L : Series T h H l) (D : Tri M) (i j x y : M) :=
  ∃ v, Coord L i j (num 0) v ∧ D v x y

theorem observedDef (c : Chain T h H l X) {D : Tri M} (f : expressed D) :
    Definable₄ (observed c.series D) := by
  unfold Definable₄ observed
  apply dp_ex
  exact dp_and (app₄ (coordDef c) (dt_var 1) (dt_var 2) (dt_const _) (dt_var 0))
    (f.dp (dt_var 0) (dt_var 3) (dt_var 4))

theorem observedAt (L : Series T h H l) (D : Tri M) (w : Row T h j) :
    observed L D i j x y ↔ D (image T j (L.col i) (num 0)) x y :=
  ⟨fun ⟨_,⟨_,e⟩,t⟩ => by cases e; exact t,fun t => ⟨_,⟨w.small,rfl⟩,t⟩⟩

#print axioms observedDef
end LTF.TOP3.Command.Heredity.Expiry

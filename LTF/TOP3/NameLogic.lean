import LTF.TOP3.NameSlots
import LTF.TOP3.OrbitOrigin
import LTF.H6.Bounded

/-! A concrete table on the ordinal and bag names. This instantiation
uses literal equality and the original membership test. It makes no
claim about the remaining axiom schemes. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d : M}
  {T : Table s t} {L : Series T h H l}

def member (_ : M) (x y : M) := mem x y

theorem membership (T : Table s t) (pos : lt (num 0) h) :
    Env.Membership (slots T pos) member := by
  refine ⟨app₂ H6.FiniteGraph.memDef (dt_var 1) (dt_var 2),?_⟩
  intro u x y j a b r m k
  exact (respects pos a b r m).2.mp k

noncomputable def cap (T : Table s t) (pos : lt (num 0) h) : M :=
  Classical.choose (bound T pos)

theorem finite (T : Table s t) (pos : lt (num 0) h) :
    Env.Finite (slots T pos) (cap T pos) :=
  ⟨Classical.choose_spec (bound T pos),okDef T pos,slotsDef T pos⟩

noncomputable abbrev domain (T : Table s t) (pos : lt (num 0) h) (d : M) :=
  Env.slots (finite T pos) d

noncomputable abbrev edits (T : Table s t) (pos : lt (num 0) h) (d : M) :=
  Env.edit (finite T pos) d

abbrev written (L : Series T h H l) (pos : lt (num 0) h) (v d : M) :=
  Command.Good L (edits T pos d) (Env.atom L d (cap T pos) member) v d

theorem compile (c : Chain T h H l X) (pos : lt (num 0) h) (hd : lt d H) :
    ∃ v, written c.series pos v d ∧
      Logic d (Test.top (Point.frame c.series (domain T pos d)))
        (tests c.series (domain T pos d) v hd) (edits T pos d).under :=
  Env.tables c (finite T pos) (membership T pos) hd

theorem seed (L : Series T h H l) (pos : lt (num 0) h) (d : M) :
    ∃ e, (domain T pos d).ok (L.col (num 0) (num 0)) e ∧
      ∀ i, lt i d → Env.At d (cap T pos) e i (ord (num 0) (num 0)) := by
  have f := L.front (num 0) (zero_le _)
  have k := lt_of_lt_of_le pos f.start
  exact Env.seed (finite T pos) d ⟨f.bound (zero_le _),ordDepth _ k k⟩

#print axioms compile
#print axioms seed
end LTF.TOP3.Command.Names

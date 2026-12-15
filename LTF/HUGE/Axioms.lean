import LTF.HUGE.Pointwise

/-! Read the actual seven entries of the challenge, indexed in their
original order. The collection and separation matrices were compiled
separately in Schema. No scheme for embeddings or measures occurs here. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm ZAx)
open LTF.B.ZFHelpers (andF orF iffF exF)
open LTF.EXPORT.SchemeCode.Reify
open LaverReflection (N fixedZF Z)
open LTF.HUGE.Finite

def clause (i : Fin 7) : Z := fixedZF.get i

theorem inFixed (i : Fin 7) : clause i ∈ fixedZF := List.get_mem _ _

namespace Entries
variable (k : Builder.{1})

def extensionality : k.out (clause 0) :=
  k.bothAll fun _ A _ B => k.arr
    (k.univ fun _ X => k.bi (k.mem X A) (k.mem X B)) (k.eqn A B)

def empty : k.out (clause 1) :=
  k.exist fun _ A => k.voidSet A

def pairing : k.out (clause 2) :=
  k.bothAll fun _ X _ Y => k.exist fun _ P => k.pr P X Y

def union : k.out (clause 3) :=
  k.univ fun _ A => k.exist fun _ U => k.univ fun _ X =>
    k.bi (k.mem X U) (k.inDomain A fun _ B => k.mem X B)

def power : k.out (clause 4) :=
  k.univ fun _ A => k.exist fun _ P => k.univ fun _ X =>
    k.bi (k.mem X P) (k.contained X A)

def infinity : k.out (clause 5) :=
  k.exist fun _ A => k.ind A

def foundation : k.out (clause 6) :=
  k.univ fun _ A => k.arr (k.neg (k.voidSet A))
    (k.inDomain A fun _ X => k.onDomain X fun _ Y => k.neg (k.mem Y A))

def noneAt (i j : Nat) : Fm := .all j (.neg (.mem j i))

def emptyForm : Fm := exF 0 (noneAt 0 1)

def infinityForm : Fm :=
  exF 0 (andF (exF 1 (andF (.mem 1 0) (noneAt 1 2)))
    (.all 1 (.imp (.mem 1 0) (exF 2 (andF (.mem 2 0)
      (.all 3 (iffF (.mem 3 2) (orF (.mem 3 1) (.eq 3 1)))))))))

def foundationForm : Fm :=
  .all 0 (.imp (.neg (noneAt 0 1))
    (exF 1 (andF (.mem 1 0) (.all 2 (.imp (.mem 2 1) (.neg (.mem 2 0)))))))

end Entries

namespace ZFC
open Entries
variable {X : Type} {r : X → X → Prop} (z : ZFC r)
include z

theorem read (i : Fin 7) (p : Exact (clause i)) : TrueIn r (p (N 0)).val :=
  z.fixed _ ⟨clause i,inFixed i,(template p (N 0)).eq⟩

theorem extForm : TrueIn r ZAx.ext.form := z.read 0 (extensionality syntaxKit)
theorem voidForm : TrueIn r emptyForm := z.read 1 (empty syntaxKit)
theorem pairForm : TrueIn r ZAx.pair.form := z.read 2 (pairing syntaxKit)
theorem unionForm : TrueIn r ZAx.union.form := z.read 3 (union syntaxKit)
theorem powerForm : TrueIn r ZAx.power.form := z.read 4 (power syntaxKit)
theorem infiniteForm : TrueIn r infinityForm := z.read 5 (infinity syntaxKit)
theorem regularForm : TrueIn r foundationForm := z.read 6 (foundation syntaxKit)

#print axioms extForm
#print axioms infiniteForm
#print axioms regularForm
end ZFC
end LTF.HUGE.Standard

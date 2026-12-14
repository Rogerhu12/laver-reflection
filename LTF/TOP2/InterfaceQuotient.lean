import LTF.TOP2.Interface
import LTF.TOP2.QuotientReading
import LTF.TOP2.QuotientSeparation

/-!
# The table input on the supplied raw edge

The table construction uses the quotient and seven separation tests.
The two limit histories supply the local ordered pairs.
The raw proof uses four cuts to build the quotient and one raw formula
for each of the seven tests. All eleven precede the width binder.

An independent power-set lemma is also useful for stronger operations.
A quotient subset can be represented outside the chosen raw set, so
first trim that set to the labels whose classes are desired.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (exF iffF)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop}

namespace Quotient

theorem rawPower (power : B.Valid r B.ZAx.power.form) (y : α) :
    G.Row r (fun x => SubsetOf r x y) := by
  let θ := setAt (fun _ => y) 0 y
  have ex : Holds r θ (exF 1 (.all 2
      (iffF (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0)))))) :=
    power (fun _ => y) y
  rw [B.holds_exF] at ex
  obtain ⟨P,row⟩ := ex
  refine ⟨P,fun x => ?_⟩
  have test : Holds r (setAt (setAt θ 1 P) 2 x)
      (iffF (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0)))) := row x
  rw [B.holds_iffF] at test
  exact test

variable (L : G.Level r)

/-- A literal subset of the chosen raw representative with the given
quotient class. Only the pullback of membership in X is separated. -/
theorem representSubset {X : L.World} {y : α} {hy : G.W r y}
    (sub : SubsetOf L.mem X (L.cls y hy))
    (cut : G.Slice r (L.Pull (fun Z => L.mem Z X))) :
    ∃ x, ∃ hx : G.W r x, SubsetOf r x y ∧ L.cls x hx = X := by
  obtain ⟨x,row⟩ := cut y
  have small : SubsetOf r x y := fun a h => ((row a).mp h).1
  have hx : G.W r x := G.W.up (fun a h => hy.down (small a h) L.toRows)
  refine ⟨x,hx,small,L.extensional ?_⟩
  intro Z
  constructor
  · intro hz
    obtain ⟨a,ha,ax,rfl⟩ := L.mem_cls.mp hz
    obtain ⟨_,mem⟩ := ((row a).mp ax).2
    exact mem
  · intro hz
    obtain ⟨a,ha,ay,rfl⟩ := L.mem_cls.mp (sub Z hz)
    exact L.edge ((row a).mpr ⟨ay,ha,hz⟩)

/-- Neither raw extensionality nor a choice of canonical representatives
is required. The raw power set is well founded because y is. -/
theorem powerOfRepresentative {y : α} (hy : G.W r y)
    (power : G.Row r (fun x => SubsetOf r x y))
    (pull : ∀ X, G.Slice r (L.Pull (fun Z => L.mem Z X))) :
    G.Row L.mem (fun X => SubsetOf L.mem X (L.cls y hy)) := by
  obtain ⟨P,row⟩ := power
  have hp : G.W r P := G.W.up (fun x h =>
    G.W.up (fun z hz => hy.down ((row x).mp h z hz) L.toRows))
  refine ⟨L.cls P hp,fun X => ⟨?_,?_⟩⟩
  · intro h Z hz
    obtain ⟨x,hx,px,rfl⟩ := L.mem_cls.mp h
    obtain ⟨z,hz,zx,rfl⟩ := L.mem_cls.mp hz
    exact L.edge ((row x).mp px z zx)
  · intro sub
    obtain ⟨x,hx,small,eq⟩ := representSubset L sub (pull X)
    exact L.mem_cls.mpr ⟨x,hx,(row x).mpr small,eq⟩

theorem powerOfRaw (power : B.Valid r B.ZAx.power.form)
    (valid : ∀ p, B.Valid r (B.ZAx.sep p).form)
    (Y : L.World) : G.Row L.mem (fun X => SubsetOf L.mem X Y) := by
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  exact powerOfRepresentative L hy (rawPower power y)
    (fun X => pullOfSeparation L (.mem 0 1) valid (fun _ => X))

#print axioms representSubset
#print axioms powerOfRaw
end Quotient

namespace Interface
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env edge)
open Interpretation (Realization)
variable {a : I.Levels} {Δ : Context 14}

/-- Four cuts for similarity, then the language cut, the assignment
range cut and the five cuts for the partial satisfaction construction. -/
def rawTableMatrices : List B.Fm := Quotient.rawMatrices tableMatrices

theorem rawTableMatrices_length : rawTableMatrices.length = 11 := by
  rw [rawTableMatrices,Quotient.rawMatrices_length,tableMatrices_length] <;> rfl

def RawTableSeparation (r : α → α → Prop) :=
  ∀ p ∈ rawTableMatrices, B.Valid r (B.ZAx.sep p).form

theorem supportOfTests (L : G.Level r) (sep : RawTableSeparation r) :
    TableSeparation L.mem :=
  Quotient.quotientSeparationOfTests L (tests := tableMatrices) sep

theorem supportOfRaw (L : G.Level r) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    Support L.mem :=
  ⟨Quotient.orderedPairs L,fun p => Quotient.quotientSeparation L p sep⟩

/-- The quotient at the original fourteen-slot assignment needs no
new labels, power set, action or quotient separation assumption. -/
def Realized (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    Realization a (env 6 σ) ∧ ∀ p, B.Valid (edge a (env 6 σ)) (B.ZAx.sep p).form

theorem inputOfRealized (supply : Realized a Δ) : Input a Δ := by
  intro M _ _ σ ctx
  obtain ⟨D,sep⟩ := supply M σ ctx
  exact ⟨D.level.World,D.level.mem,⟨D.reading⟩,supportOfRaw D.level sep⟩

/-- All representation assumptions hold at the original six labels.
The statements use the raw arithmetic edge with literal equality. -/
def FixedRawInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    G.Rows (edge a (env 6 σ)) ∧ RawTableSeparation (edge a (env 6 σ))

theorem inputOfFixedRaw (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (supply : FixedRawInput a Δ) : InputOfTests a Δ := by
  intro M _ _ σ ctx
  obtain ⟨rows,sep⟩ := supply M σ ctx
  let L := Quotient.levelOfTests (tests := tableMatrices) rows sep
  have D := Interpretation.realizeRaw a (env 6 σ) L upper same
  exact ⟨L.World,L.mem,⟨D.reading⟩,supportOfTests L sep⟩

theorem componentsOfFixedRaw (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (supply : FixedRawInput a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsOfTests (inputOfFixedRaw upper same supply) P

/-- With the literal well-foundedness and similarity tests, even the
level and its link relation are constructed from raw rows and separation. -/
def RawInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    G.Rows (edge a (env 6 σ)) ∧ ∀ p, B.Valid (edge a (env 6 σ)) (B.ZAx.sep p).form

theorem inputOfRaw (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (supply : RawInput a Δ) : Input a Δ := by
  apply inputOfRealized
  intro M _ _ σ ctx
  obtain ⟨rows,sep⟩ := supply M σ ctx
  exact ⟨Interpretation.realizeRaw a (env 6 σ)
    (Quotient.levelOfSeparation rows sep) upper same,sep⟩

theorem componentsOfRaw (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (supply : RawInput a Δ) (P : Premises a Δ) : Components a Δ :=
  components (inputOfRaw upper same supply) P

#print axioms rawTableMatrices_length
#print axioms supportOfTests
#print axioms componentsOfFixedRaw
#print axioms supportOfRaw
#print axioms inputOfRealized
#print axioms componentsOfRaw
end Interface
end LTF.TOP2

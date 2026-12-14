import LTF.TOP2.TagProjection

/-!
# Direct table input from seven tests on the guarded levels

The first raw formula extends similarity by one ordered pair.
The six remaining formulas translate the language, range, overlap,
completion, entries and extension matrices. Their equality test is
raw similarity throughout. None requires raw diagonal separation.

The selected context supplies the trial and the positive path marker.
The tests below are still hypotheses at the six given witnesses.
-/
namespace LTF.TOP2.TagInput
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B.Fm (setAt)
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path q)
open LTF.TOP2.Interface
open LTF.TOP2.TagLevel (Point reader relation)
open LTF.TOP2.Quotient

def rawSevenMatrices : List B.Fm :=
  RawCut.extended.body :: sixMatrices.map (fun t => (Quotient.matrix t).body)

theorem rawSevenMatrices_length : rawSevenMatrices.length = 7 := by
  rw [rawSevenMatrices,List.length_cons,List.length_map,sixMatrices_length]

variable {α : Type} {r : α → α → Prop}

def Seven (r : α → α → Prop) :=
  ∀ t ∈ rawSevenMatrices, B.Valid r (B.ZAx.sep t).form

theorem extensionOf (tests : Seven r) : TagBisim.ExtensionCut r := by
  intro t a b u
  let σ := fun i : Nat => if i = 1 then t else if i = 2 then a else b
  obtain ⟨d,row⟩ := separate (p := RawCut.extended.body)
    (tests RawCut.extended.body (.head _)) σ u
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl
    (RawCut.holds_extended (r := r) (θ := setAt σ 0 x)))⟩

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M}
  {a : I.Levels} {f P : Form 10}

theorem empty (f P : Form 10) (ρ : Fin 8 → M)
    (p : M) (hp : sat (ext p ρ) (first path)) : ∃ z, G.EmptyAt (relation f P ρ) z := by
  refine ⟨⟨_,TagMarker.number f reader ρ p hp (num 0)⟩,?_⟩
  intro x e
  let o := Intersections.combine f reader (Probes.test f reader P)
  obtain ⟨i,_,lt0⟩ := (TagLevel.underNumber f o ρ x.val (num 0)).mp e
  exact not_lt_zero i lt0

/-- The projection and all six evaluations use C.reading. In
particular the source and target objects have the same equality. -/
theorem atTrial (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
    (tests : Seven (relation f P ρ)) :
    ∃ C : Typed.Laws a ρ, TableSeparation C.mem := by
  let C := TagReading.laws shape upper same tr p hp (extensionOf tests)
  obtain ⟨π,H⟩ := TagProjection.ofReading shape upper same tr p hp C.reading
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  have rows := TagLevel.rows f P ρ tr p hp pos
  obtain ⟨z,no⟩ := empty f P ρ p hp
  exact ⟨C,H.support (TagLevel.well f P ρ tr p hp) rows no
    (fun t h => tests t (.tail _ h))⟩

variable (rd : I.Lines.Reading) (o : Form 13) {D : Form 14}

/-- Closure already holds at the eight original parameters. -/
theorem closed (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge) :
    Proof (rd.qualified (q f o)) (Rows.closed a) := by
  apply I.consequence
  intro N _ _ σ ctx
  have sel : SatCtx σ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) σ sel
  obtain ⟨p,hp,_⟩ := TagRecord.marker f o σ tr (ctx _ (.head _))
  exact TagReading.closed shape upper tr p hp

/-- Only the tests require the six additional parameters. -/
def Tests (a : I.Levels) (f P : Form 10) (D : Form 14) :=
  ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N),
    SatCtx σ (Typed.context6 a (rd.qualified (q f o)) D) →
    Seven (relation f P (env 6 σ))

theorem input (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tests : Tests rd o a f P D) :
    InputOfTests a (Typed.context6 a (rd.qualified (q f o)) D) := by
  intro N _ _ σ ctx
  let Γ := rd.qualified (q f o)
  have rest : SatCtx σ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  let ρ := env 6 σ
  have base : SatCtx ρ Γ := fun _ h => Typed.raisedSat 6 σ rest _ (.tail _ h)
  have sel : SatCtx ρ rd.selected := fun _ h => base _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  obtain ⟨p,hp,_⟩ := TagRecord.marker f o ρ tr (base _ (.head _))
  obtain ⟨C,sep⟩ := atTrial shape upper same tr p hp (tests N σ ctx)
  exact ⟨C.World,C.mem,⟨C.reading⟩,sep⟩

theorem components (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tests : Tests rd o a f P D)
    (fields : Premises a (Typed.context6 a (rd.qualified (q f o)) D)) :
    Components a (Typed.context6 a (rd.qualified (q f o)) D) :=
  componentsOfTests (input rd o shape upper same tests) fields

#print axioms rawSevenMatrices_length
#print axioms extensionOf
#print axioms empty
#print axioms atTrial
#print axioms closed
#print axioms input
#print axioms components
end LTF.TOP2.TagInput

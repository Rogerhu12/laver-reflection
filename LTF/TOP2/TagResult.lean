import LTF.TOP2.TagProjection
import LTF.TOP2.TagRel

/-!
# Closure and reading on the certified names

The edge uses the arithmetic certificate on both endpoints. On that
domain the path observations provide the equivalence of similarity.
Arithmetic closure and all reading laws follow before any separation
tests. The rank obstruction for this presentation is in TagLimit.
-/
namespace LTF.TOP2.TagResult
open Laver.Arith LTF.A.Model LTF.L1
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path q)
open LTF.TOP2.Interface
open LTF.TOP2.TagLevel (reader)
open LTF.TOP2.TagReads (test R)

def padded (f : Form 10) :=
  Interface.Tag.padded (TagAdmit.domain f (test f)) (TagAdmit.edgeForm f (test f))

variable {M : Type} [Ops M] {ρ : Fin 8 → M} {a : I.Levels} {f : Form 10}

theorem component (shape : a.edge = padded f) (ρ : Fin 8 → M) :
    Padding.Component (R f ρ) (Rows.edge a ρ) (fun x => x.val) :=
  Interface.Tag.component (U := TagAdmit.domain f (test f))
    (E := TagAdmit.edgeForm f (test f)) shape (TagAdmit.fits f (test f) ρ)

variable [IsPA M]

theorem empty (f : Form 10) (ρ : Fin 8 → M)
    (p : M) (hp : sat (ext p ρ) (first path)) : ∃ z, G.EmptyAt (R f ρ) z := by
  refine ⟨⟨_,TagAdmit.number f (test f) ρ p hp (num 0)⟩,?_⟩
  intro x e
  let o := Intersections.combine f reader (Probes.test f reader (test f))
  obtain ⟨i,_,lt0⟩ := (TagLevel.underNumber f o ρ x.val (num 0)).mp e
  exact not_lt_zero i lt0

theorem laws (shape : a.edge = padded f)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path)) :
    Typed.Laws a ρ := by
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  exact TagReading.lawsOn (component shape ρ) (TagAdmit.well f (test f) ρ tr p hp)
    upper same (TagRel.equivalence f ρ tr p hp pos)

variable (rd : I.Lines.Reading) (o : Form 13)

/-- Closure already holds at the eight original parameters. -/
theorem closed (shape : a.edge = padded f)
    (upper : a.upper = Endpoint.Raw.well a.edge) :
    Proof (rd.qualified (q f o)) (Rows.closed a) := by
  apply I.consequence
  intro N _ _ σ ctx
  have sel : SatCtx σ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) σ sel
  obtain ⟨p,hp,_⟩ := TagRecord.marker f o σ tr (ctx _ (.head _))
  exact TagReading.closedOn (component shape σ)
    (TagAdmit.well f (test f) σ tr p hp) upper

#print axioms component
#print axioms empty
#print axioms laws
#print axioms closed
end LTF.TOP2.TagResult

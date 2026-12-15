import LTF.TOP2.TagFresh
import LTF.TOP2.LanguageExtension
import LTF.TOP2.InterfaceTag
import LTF.G.CodedUnit

/-!
# Old subrows from the cut law on an extended coded edge

There are three edges here. Membership on the old component uses the
original reader. The cut law applies to the extended reader. The edge
in the final table input pads the original component with singleton
loops. All three readings use the same eight arithmetic parameters.

At a designated record, every alternative reader has the same replies.
This transports the query law with its witness unchanged. The cut law
itself is required for the extended edge.
-/
namespace LTF.TOP2.TagCut
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn atRel pop)
open LTF.G.UnitPA.Coded (data levels q truthTag history reading)
open LTF.D.Internal.Supply (trial5)
open LTF.E.Coded.PAQuery (descriptor input)

variable {M : Type} [Ops M]

/-- A designated record is observed at the same answer time for
both readers, for all inputs, including nonstandard ones. -/
private theorem readAt (f : Form 10) (o v : Form 13) (ρ : Fin 8 → M) (z k x y : M)
    (tag : sat (ext z ρ) truthTag)
    (ans : sat (ext y (ext x (ext k (ext z ρ)))) (q f o).read) :
    sat (ext y (ext x (ext k (ext z ρ)))) (q f v).read := by
  let σ := ext y (ext x (ext k (ext z ρ)))
  let τ := ext (val σ (q f o).answer) σ
  have tagged : sat τ truthTag.lift.lift.lift.lift := by
    unfold τ σ
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
    exact tag
  rw [I.Query.read,sat_inst] at ans ⊢
  change sat τ (.and (q f o).inRange.lift (reading o)) at ans
  change sat τ (.and (q f o).inRange.lift (reading v))
  rw [sat_and,reading,sat_and] at ans ⊢
  exact ⟨ans.1,fun _ => ans.2.1 tagged,fun off => (off tagged).elim⟩

theorem replies (f : Form 10) (o v : Form 13) (ρ : Fin 8 → M) (z : M)
    (hz : sat (ext z ρ) (q f o).record)
    (all : sat (ext z ρ) (data f o).replies) :
    sat (ext z ρ) (data f v).replies := by
  have tag : sat (ext z ρ) truthTag :=
    ((sat_and (ext z ρ) truthTag history).mp (((data f o).record_spec ρ z).mp hz).1).1
  intro k x y scope
  have e := (sat_iff ..).mp (all k x y scope)
  exact (sat_iff ..).mpr ⟨fun h => e.mp (readAt f v o ρ z k x y tag h),
    fun h => readAt f o v ρ z k x y tag (e.mpr h)⟩

private theorem changeReader (f : Form 10) (o v : Form 13) (ρ : Fin 8 → M)
    (law : sat ρ (q f o).law) : sat ρ (q f v).law := by
  rw [I.Query.law,sat_ex] at law ⊢
  obtain ⟨z,h⟩ := law
  obtain ⟨hz,all⟩ := (sat_and ..).mp h
  exact ⟨z,(sat_and ..).mpr ⟨hz,replies f o v ρ z hz all⟩⟩

theorem law (f : Form 10) (o v : Form 13) (ρ : Fin 8 → M) :
    sat ρ (q f o).law ↔ sat ρ (q f v).law :=
  ⟨changeReader f o v ρ,changeReader f v o ρ⟩

def prior (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (x : M) :=
  sat (ext x ρ) (data f o).old

def oldEdge (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (x y : M) :=
  sat (ext x (ext y ρ)) (data f o).edge

def guarded (f : Form 10) (o : Form 13) (T : Form 11) (ρ : Fin 8 → M) (code x : M) :=
  prior f o ρ x ∧ sat (LabelMatrices.inputs ρ code (num 0) x) T

def program (f : Form 10) (o : Form 13) : Form 11 :=
  TagTest.program (data f o).old (data f o).edge

def extended (f : Form 10) (o : Form 13) (T : Form 11)
    (lower upper : Form 9) (sim : Form 10) : I.Levels :=
  levels f (Extension.extend f o T) lower upper sim

variable (f : Form 10) (o : Form 13) (T : Form 11)
  (lower upper : Form 9) (sim : Form 10)

theorem copyAt (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) (extended f o T lower upper sim).copy ↔
      prior f o ρ x ∧ x = y :=
  (data f o).copy_spec ρ x y

theorem namedOld (ρ : Fin 8 → M) (y : M) :
    sat (ext y ρ) (Rows.old (extended f o T lower upper sim)) ↔ prior f o ρ y := by
  simp only [Rows.old,sat_ex,atRel 2,pop 0,pop 1]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hx,e⟩ := (copyAt f o T lower upper sim ρ x y).mp h
    exact e ▸ hx
  · exact fun h => ⟨y,(copyAt f o T lower upper sim ρ y y).mpr ⟨h,rfl⟩⟩

variable [IsPA M]

/-- For every query and old parent the extended cut law gives an
old child. The child works for all raw inputs. The output guard is
retained even on inputs which do not lie in the old component. -/
theorem fromCut (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (cut : sat ρ (Rows.cut (extended f o T lower upper sim))) :
    TagTest.Rows (prior f o ρ) (oldEdge f o ρ) (guarded f o T ρ) := by
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  intro code a ha
  obtain ⟨p,hp,_⟩ := ((data f o).old_spec ρ a).mp ha
  let c := pair p (TagFresh.tail p)
  let w := pair c (pair (descriptor (input σ)) code)
  let d := data f (Extension.extend f o T)
  have observe (x : M) : sat (ext x (ext w ρ)) d.edge ↔ guarded f o T ρ code x :=
    Extension.output f o T ρ (u := input σ) trial p (TagFresh.tail p) hp
      (TagFresh.fresh f o ρ p (num 0) hp) code x
  simp only [Rows.cut,sat,sat_ex,sat_and,sat_iff,atUn 1,atUn 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3] at cut
  obtain ⟨b,hb,row⟩ := cut a ((namedOld f o T lower upper sim ρ a).mpr ha) w
  have old := (namedOld f o T lower upper sim ρ b).mp hb
  refine ⟨b,old,fun x => ?_⟩
  exact (Extension.old f o T ρ x b old).symm.trans
    ((row x).trans (and_congr (Extension.old f o T ρ x a ha) (observe x)))

theorem requests (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (cut : sat ρ (Rows.cut (extended f o (program f o) lower upper sim))) :
    TagTest.Requests (data f o).old (data f o).edge ρ (prior f o ρ) (oldEdge f o ρ) :=
  TagTest.requestsOfRows (fromCut f o (program f o) lower upper sim ρ tr cut)
    (fun _ _ _ _ x _ => ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩)

/-- The row operations are on the old component. The PA cut proof is
about the extended levels in their own qualified context. Only the
query law is transported to apply that proof at the same parameters. -/
theorem source (rd : I.Lines.Reading)
    (rows : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N),
      SatCtx ρ (rd.qualified (q f o)) →
        G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ)))
    (cut : Proof (rd.qualified (q f (Extension.extend f o (program f o))))
      (Rows.cut (extended f o (program f o) lower upper sim))) :
    Interface.Tag.Source (data f o).old (data f o).edge (rd.qualified (q f o)) := by
  intro N _ _ ρ ctx
  have sel : SatCtx ρ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr : sat ρ trial5.lift.lift.lift := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  have newLaw := (law f o (Extension.extend f o (program f o)) ρ).mp (ctx _ (.head _))
  have atCut := soundCtx cut ρ (sel.cons newLaw)
  exact ⟨prior f o ρ,oldEdge f o ρ,⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩,
    rows N ρ ctx,requests f o lower upper sim ρ tr atCut⟩

#print axioms replies
#print axioms law
#print axioms copyAt
#print axioms namedOld
#print axioms fromCut
#print axioms requests
#print axioms source
end LTF.TOP2.TagCut

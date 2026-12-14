import LTF.TOP2.TagHeight
import LTF.TOP2.TagResult

/-!
# The guarded presentations cannot realize a limit rank

The least-level argument applies both to the original collection
of old labels and to its certified restriction. For the latter the
arithmetic reading is constructed at the actual selected trial.

Only the original domain, left limit and source rank tests occur
in the failed tuple. There is no separation scheme, satisfaction
table hypothesis or assumption on the index above omega.
-/
namespace LTF.TOP2.TagLimit
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B.EmbeddingFormula (limit rankStage)
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path q)
open LTF.TOP2.Interface
open LTF.TOP2.TagLevel (reader)
open LTF.TOP2.TagReads (test)
open LTF.TOP3 (Reading)

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {a : I.Levels}
  {f P : Form 10} {β : Type} {s : β → β → Prop} {l V : β}

/-- On all the old labels the conclusion holds for any reading
of the given formulas, without picking an extended scan. -/
theorem original (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
    (R : Reading a ρ s) (lim : G.Limit s l) (rank : H6.Rank.Stage s l V) : False := by
  obtain ⟨π,H⟩ := TagProjection.ofReading shape upper same tr p hp R
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  exact TagHeight.noRank f (Probes.test f reader P) ρ
    (U := TagCut.prior f reader ρ) (TagReading.guard f) (fun _ => Iff.rfl) H
    (fun _ h => h) tr p hp (TagMarker.number f reader ρ p hp (num 0))
    (H.rows (TagLevel.rows f P ρ tr p hp pos)) V (rankBound lim rank)

/-- The certified subdomain retains both the height bound and the
numeric child restriction. The target world can be any reading. -/
theorem certified (shape : a.edge = TagResult.padded f)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
    (R : Reading a ρ s) (lim : G.Limit s l) (rank : H6.Rank.Stage s l V) : False := by
  have good := TagAdmit.well f (test f) ρ tr p hp
  obtain ⟨π,H⟩ := TagProjection.ofComponent (TagResult.component shape ρ) good upper same R
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  exact TagHeight.noRank f (Probes.test f reader (test f)) ρ
    (U := TagAdmit.Admit f (test f) ρ) (TagAdmit.domain f (test f))
    (TagAdmit.admitAt f (test f) ρ) H (fun _ h => TagAdmit.prior f (test f) ρ h)
    tr p hp (TagAdmit.number f (test f) ρ p hp (num 0))
    (H.rows (TagAdmit.rows f (test f) ρ tr p hp pos)) V (rankBound lim rank)

variable (rd : I.Lines.Reading) (o : Form 13)
  (shape : a.edge = TagResult.padded f)
  (upper : a.upper = Endpoint.Raw.well a.edge)
  (same : a.sim = Endpoint.Raw.sim a.edge)

include shape upper same in
theorem failureAt (σ : Fin 14 → M) (base : SatCtx (env 6 σ) (rd.qualified (q f o)))
    (d : sat σ (Top.domain a)) (left : sat σ (Top.leftLimit a))
    (source : sat σ (Top.sourceRank a)) : False := by
  let ρ := env 6 σ
  have sel : SatCtx ρ rd.selected := fun _ h => base _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  obtain ⟨p,hp,_⟩ := TagRecord.marker f o ρ tr (base _ (.head _))
  let C := TagResult.laws shape upper same tr p hp
  obtain ⟨θ,names⟩ := Interface.labels σ C.reading d
  have read (b : B.ArithGraph.Scoped 6) :
      sat σ (Top.part a 6 b) ↔ B.Fm.Holds C.mem θ b.body :=
    C.reading.part b σ θ rfl names
  have lim : G.Limit C.mem (θ 1) :=
    (holds_limit (r := C.mem) (θ := θ) (m := 6) 1).mp ((read (limit 1)).mp left)
  have rank : H6.Rank.Stage C.mem (θ 1) (θ 3) :=
    (H6.Rank.stageAt ..).mp ((read (rankStage 1 3)).mp source)
  exact certified shape upper same tr p hp C.reading lim rank

include shape upper same in
theorem noSourcePA :
    Proof (Top.raised (rd.qualified (q f o)) 6)
      (.imp (Top.domain a) (.imp (Top.leftLimit a) (.neg (Top.sourceRank a)))) := by
  apply I.consequence
  intro N _ _ σ ctx d left source
  exact failureAt rd o shape upper same σ (Typed.raisedSat 6 σ ctx) d left source

include shape upper same in
theorem noPremises {D : Form 14}
    (fields : Premises a (Typed.context6 a (rd.qualified (q f o)) D))
    (σ : Fin 14 → M) (ctx : SatCtx σ (Typed.context6 a (rd.qualified (q f o)) D)) :
    False := by
  let Γ := rd.qualified (q f o)
  have rest : SatCtx σ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  have base : SatCtx (env 6 σ) Γ := fun _ h => Typed.raisedSat 6 σ rest _ (.tail _ h)
  exact failureAt rd o shape upper same σ base (soundCtx fields.labels σ ctx)
    (soundCtx fields.left σ ctx) (soundCtx fields.source σ ctx)

#print axioms original
#print axioms certified
#print axioms failureAt
#print axioms noSourcePA
#print axioms noPremises
end LTF.TOP2.TagLimit

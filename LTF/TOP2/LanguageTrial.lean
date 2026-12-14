import LTF.TOP2.BranchTrial

/-!
# Retaining failed trials through the original line induction

At the six local slots the trial, its length and its valuation have
already been chosen. Retain the failures of the same d,a,b from the
outer contradiction. Lifting twice more puts this fact underneath
the proof segment and the active numeral. The original selected
context, query, observation, high formula and seven other origins
are unchanged.

This supplies an additional lower consumer. Its high implication
is used only in the counterargument. It does not derive the
unconditional high proof of H6.Pieces.implementationLower.
-/
namespace LTF.TOP2.TrialLower
open Laver.Arith LTF.A.Model
open LTF.F.Internal
open LTF.H6
open LTF.H6.Pieces
open LTF.I.References (splitEnv segmentValid satSegment)
open LTF.I.Lines (Reading valid interpreted)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
open LTF.F.Joint.Decode (pop)
variable {M : Type} [Ops M]

/-- The first three new slots are z, the trial, and its count. -/
def counter : Form 6 := I.datum.fails.lift.lift.lift

/-- The last two lifts cross t and m. The resulting formula has
exactly the eight slots of the original observation. -/
def retained : Form 8 := counter.lift.lift

theorem underFive (ρ : Fin 8 → M) (p : Form 3) :
    sat ρ p.lift.lift.lift.lift.lift ↔ sat (Branch.base ρ) p := by
  have e : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2)
      (ext (ρ 3) (ext (ρ 4) (Branch.base ρ))))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun l => ?_) k
    · rfl
    refine Fin.cases ?_ (fun a => ?_) l
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) a <;> rfl
  conv =>
    lhs
    rw [e]
  rw [sat_lift,sat_lift,sat_lift,sat_lift,sat_lift]

private theorem accepted :
    Proof selected I.datum.accepted.lift.lift.lift.lift.lift := by
  have localProof : Proof (Time.localCtx r.plan) I.datum.accepted.lift.lift.lift :=
    .hyp (.tail _ (.tail _ (.head _)))
  have line : Proof (Time.context r) I.datum.accepted.lift.lift.lift.lift :=
    (A.Outer.wk localProof).more _
  exact (A.Outer.wk ((line.more _).more active)).more _

variable [IsPA M]

theorem badAt (ρ : Fin 8 → M) (g : SatCtx ρ selected) (h : sat ρ retained) :
    SatCtx (Branch.base ρ) I.Schedule.bad := by
  apply SatCtx.cons
  · exact SatCtx.cons (fun _ j => (List.not_mem_nil j).elim)
      ((underFive ρ I.datum.accepted).mp (soundCtx accepted ρ g))
  · exact (underFive ρ I.datum.fails).mp h

/-- All future certificates in this use the same d,a,b. No new
realization is required to have the old valuation z. -/
theorem branch (f : Form 11) :
    Proof (Route.Observed :: qualified)
      (.imp retained (Branch.lateF (Branch.certificate Branch.Trial.cover f))) := by
  apply I.consequence
  intro N _ _ ρ g h
  have bad := badAt ρ (pop (pop g)) h
  exact (Branch.atLate _ ρ).mpr
    (Branch.lateCover Branch.Trial.cover f ρ (Branch.Trial.allCovers ρ bad))

def High := Proof (Route.Observed :: qualified)
  (.imp retained (atHeight.inst Reading.height))

private theorem bottom (high : High) :
    Proof (retained :: selected) (segmentValid truth).lift := by
  have conditional : Proof selected (.imp retained (atHeight.inst Reading.height)) :=
    (Proof.intro ((Proof.intro high).mp observed)).mp law
  have hi : Proof (retained :: selected) (atHeight.inst Reading.height) :=
    (conditional.more _).mp (.here _ _)
  exact H6.Pieces.zero.mp (G.Derivation.descend atHeight Reading.height H6.Pieces.back hi)

/-- Use the original checker and all four unchanged line consumers.
Only the instance case uses the retained assumption. -/
private theorem segment (logic : Origin (I.Instruction.logical (.var 0)))
    (zf : Origin (I.Instruction.zf (.var 0))) (high : High)
    (ρ : Fin 6 → M) (t : M) (failed : sat ρ counter)
    (g : SatCtx (ext t ρ) ctx) : sat (ext t ρ) (segmentValid truth) := by
  rw [satSegment]
  intro st c ok
  apply Classical.byContradiction
  intro no
  have deny {tag : Form 7} (given : Origin tag) : ¬ sat (ext t ρ) tag :=
    fun h => no ((satSegment ρ t truth).mp (soundCtx given _ g h) st c ok)
  have absent : ¬ sat (ext t ρ) (I.Instruction.scheme (.var 0)) := by
    intro yes
    obtain ⟨m,inst⟩ := (sat_ex ..).mp yes
    have act : sat (ext t ρ) active :=
      (sat_and ..).mpr ⟨(I.References.satInTape ρ t).mpr st,
        (sat_ex ..).mpr ⟨c,(I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mpr ok⟩⟩
    have sel : SatCtx (ext m (ext t ρ)) selected :=
      ((raise_iff m).mpr (g.cons act)).cons inst
    have keep : sat (ext m (ext t ρ)) retained :=
      (sat_lift ..).mpr ((sat_lift ..).mpr failed)
    have result := soundCtx (bottom high) _ (sel.cons keep)
    exact no ((satSegment ρ t truth).mp ((sat_lift ..).mp result) st c ok)
  have casesAt := B.HeadCheck.checkedHead (ext t (ext c Fin.elim0)) (.var 0) (.var 1) ok
  have split := B.HeadCheck.realize (ext t ρ) casesAt rfl
  change (¬ sat (ext t ρ) (I.Instruction.logical (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.zf (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.scheme (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.mp (.var 0))) →
    sat (ext t ρ) (I.Instruction.gen (.var 0)) at split
  exact deny generalize (split (deny logic) (deny zf) absent (deny modus))

/-- Run the same internal induction on proof-segment codes. -/
theorem interpretAt (logic : Origin (I.Instruction.logical (.var 0)))
    (zf : Origin (I.Instruction.zf (.var 0))) (high : High) :
    Proof (counter :: Time.localCtx r.plan) (interpreted truth) := by
  let P := segmentValid truth
  let Γ := counter :: Time.localCtx r.plan
  have step : Proof (Code.below P :: raiseCtx Γ) P := by
    apply I.consequence
    intro N _ _ σ g
    obtain ⟨ρ,t,rfl⟩ := splitEnv σ
    have st : sat (ext t ρ) (Code.below P) := g _ (.head _)
    have localFacts : SatCtx ρ Γ := (raise_iff t).mp (pop g)
    have old : sat (ext t ρ) (Code.below (valid truth)) := by
      apply (I.Lines.below_iff ρ t (valid truth)).mpr
      intro u hu
      exact suffix ρ u ((I.Lines.below_iff ρ t P).mp st u hu)
    have previous := (raise_iff t).mpr (pop localFacts)
    exact segment logic zf high ρ t (localFacts _ (.head _)) ((previous.cons old).cons st)
  have all : Proof Γ (.all (Code.below P)) :=
    ((Proof.base (Laver.Arith.Peano.induction (Code.below P))).mp (I.Lines.base Γ P)).mp
      (.gen (.intro ((I.Lines.append Γ P).mp step)))
  apply Time.concludeAt (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))
  apply I.consequence
  intro N _ _ ρ g t
  apply (I.Lines.below_iff ρ t _).mpr
  intro u hu
  exact suffix ρ u ((I.Lines.below_iff ρ t P).mp (soundCtx all ρ g t) u hu)

private theorem atCounter
    (interp : Proof (counter :: Time.localCtx r.plan) (interpreted truth))
    (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence) (ρ : Fin 3 → M)
    (bad : SatCtx ρ I.Schedule.bad) : sat ρ I.datum.truth := by
  obtain ⟨i,u,z,g⟩ := Bypass.selected SUPPLY.Output.closedCover ρ bad
  let σ := ext z (ext u (ext i ρ))
  by_cases sp : sat σ Binders.special
  · exact (H.implementation_truth ρ).mpr (Route.special σ ltH sp)
  have h : sat σ counter := by
    unfold σ counter
    rw [sat_lift,sat_lift,sat_lift]
    exact bad _ (.head _)
  have readAt := soundCtx interp σ (g.cons h)
  have no : sat σ (.neg Binders.special) := sp
  exact (Bypass.ordinaryClash ρ i u z ((g.cons readAt).cons no)).elim

/-- The original counterargument supplies the retained fact by
buildFailures before choosing i,u,z. Its discharge uses the same
fixed backend and the same block and assignment parameters. -/
theorem implementationLower
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : High) : PA (.imp ltSentence I.reflection) := by
  have reader := interpretAt (Logic.line inst dist subst) (ZF.line unions powers sep repl) high
  rw [← I.sameSentence]
  apply I.consequence
  intro N _ _ σ _
  have emp : σ = Fin.elim0 := F.Joint.Decode.emptyEq
  rw [emp]
  intro ltH b a t check
  let ρ := ext t (ext a (ext b Fin.elim0))
  apply Classical.byContradiction
  intro miss
  have assumptionCtx : SatCtx ρ (.neg I.datum.truth :: I.datum.context) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ j => (List.not_mem_nil j).elim
        · unfold ρ
          rw [sat_lift,sat_lift,sat_lift]
          exact ltH
      · exact check
    · exact miss
  have failures := soundCtx (I.datum.buildFailures H6.Pieces.supplied) ρ assumptionCtx
  have bad : SatCtx ρ I.Schedule.bad := by
    apply SatCtx.cons
    · exact SatCtx.cons (fun _ j => (List.not_mem_nil j).elim) check
    · exact failures
  exact miss (atCounter reader ltH ρ bad)

/-- A fixed observation formula can be chosen by the high proof.
Its late certificates come from the actual closed cover. -/
theorem fromBranch (f : Form 11)
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : Proof (Route.Observed :: qualified)
      (.imp (Branch.lateF (Branch.certificate Branch.Trial.cover f))
        (atHeight.inst Reading.height))) : PA (.imp ltSentence I.reflection) := by
  apply implementationLower inst dist subst unions powers sep repl
  exact Proof.intro ((high.more retained).mp (((branch f).more retained).mp (.here _ _)))

#print axioms badAt
#print axioms branch
#print axioms interpretAt
#print axioms implementationLower
#print axioms fromBranch
end LTF.TOP2.TrialLower

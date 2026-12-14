import LTF.SUPPLY.BlankMatrix
import LTF.SUPPLY.BlankCover
import LTF.H6.SupplyEnd
import LTF.Integration.Readback

/-! Reassemble the two empty-path sequents from matrix readback.
The rejection input concerns only the original arithmetic instance
and is independent of the path, trial, names and translation proof. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model
open LTF.H6.Binders (TrialAt Number InstanceAt)
open LTF.I.Translate.PrefixPA (Accept)
open LTF.F.Joint.Decode (completeCtx coordinate emptyEq)
open LTF.F.Internal
open LaverReflection (N slot someF both)
open LTF.Endpoint.Signs (value assignment)

variable {M : Type} [Ops M] [IsPA M]

def InputRejects : Prop :=
  ∀ (ρ : Fin 3 → M), SatCtx ρ I.Schedule.bad → ∀ t m b c,
    InstanceAt (ext m (ext t ρ)) b → b = pair t c → ¬ Accept t c (num 0)

def MatrixInput : Prop := ∀ (N : Type) [Ops N] [IsPA N], MatrixReads (M := N)
def RejectionInput : Prop := ∀ (N : Type) [Ops N] [IsPA N], InputRejects (M := N)

theorem numberReads (ρ : Fin 5 → M) (x v e k : M)
    (trial : ∃ u, TrialAt ρ u)
    (h : sat (ext x (ext v (ext e (ext k ρ)))) H6.block.number) : Number x := by
  have names := (H6.Binders.namesAt ρ (ext x (ext v (ext e (ext k ρ))))
    (fun w => both (w.dom (slot 8)) (someF fun a =>
      both (value a (N 0) (slot 8))
        (both (assignment w a)
          (H6.Read.positive (N (B.ArithGraph.natural (m := 1) 0).body.code) a))))
    (by
      intro u
      repeat' first | apply coordinate | rfl | exact emptyEq)).mp h
  obtain ⟨u,hu⟩ := trial
  exact (H6.Binders.numberBodyAt
    (ext u (ext x (ext v (ext e (ext k ρ)))))).mp (names u hu)

theorem emptySignOfMatrix (read : MatrixInput) (reject : RejectionInput) :
    Proof I.Schedule.bad (LTF.F.Live.emptySign H6.block) := by
  apply completeCtx
  intro N o pa ρ ctx
  rw [LTF.F.Live.emptySign,sat]
  intro t
  rw [sat]
  intro m
  rw [sat]
  intro _
  rw [sat]
  intro zero
  have ht : t = num 0 := zero
  subst t
  rw [sat,sat_inst]
  intro yes
  obtain ⟨b,c,inst,tag,hc⟩ := selectedReads (read N)
    (trialForNames ρ ctx (num 0) m) numericalNil yes
  exact reject N ρ ctx (num 0) m b c inst tag
    ((I.Translate.PrefixPA.zero c (num 0)).mpr hc)

theorem noOpeningOfMatrix (read : MatrixInput) (reject : RejectionInput) :
    Proof I.Schedule.bad (LTF.F.Live.noOpening H6.block) := by
  apply completeCtx
  intro N o pa ρ ctx
  rw [LTF.F.Live.noOpening,sat]
  intro t
  rw [sat]
  intro m
  rw [sat]
  intro _
  rw [sat]
  intro k
  rw [sat]
  intro count
  have ht : t = S k := count
  rw [sat]
  intro e
  rw [sat]
  intro empty
  have he : e = num 0 := empty
  subst e
  rw [sat]
  intro v
  rw [sat]
  intro x
  rw [sat]
  intro tag
  have hv : v = pair x (num 0) := tag
  rw [sat]
  intro digit
  rw [sat,sat_lift,Chase.childAt,sat_sub]
  have f : (fun j => val (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))
      ((Sub.shift 6).up j)) = ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f]
  intro yes
  have trial := trialForNames ρ ctx t m
  obtain ⟨n,hx⟩ := H6.Binders.numeralOf
    (numberReads (ext m (ext t ρ)) x v (num 0) k trial digit)
  have state := (H6.Binders.stateAt (ext m (ext t ρ)) v k).mp yes
  rw [hv,hx] at state
  obtain ⟨b,c,inst,hb,hc⟩ := residualReads (read N) trial (numericalNil.append n) state
  have good : Accept t c (num 0) := by
    rw [ht]
    exact (I.Translate.PrefixPA.succ k c (num 0)).mpr ⟨n,hc⟩
  exact reject N ρ ctx t m b c inst hb good

theorem coverOfMatrix (read : MatrixInput) (reject : RejectionInput) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  coverOfBlank (emptySignOfMatrix read reject) (noOpeningOfMatrix read reject)

#print axioms numberReads
#print axioms emptySignOfMatrix
#print axioms noOpeningOfMatrix
#print axioms coverOfMatrix
end LTF.SUPPLY.Blank

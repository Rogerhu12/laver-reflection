import LTF.I.EndpointUse

/-! Transport between interpretations *through* the truth of the same
closed arithmetic block. At a challenged trial we use a single legal
assignment, whose existence is a separate interpretation hypothesis.
No witness is commuted with a universal bound. -/
namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open Endpoint
open LaverReflection (slot N plus inc)

def atIndex := inc (plus (slot 0) (slot 1))
def trialAt : Form 12 :=
  datum.trial.sub (Fin.cases (slot 11 12) (Fin.cases (atIndex 12)
    (fun j => slot (2 - j.val) 12)))
def world := Signs.bottom (slot 11) atIndex
def legal : Form 13 := Signs.assignment world (slot 12) 13
def positive : Form 13 := Signs.positive world (slot 10) (slot 12) 13
def binds : Form 13 := Signs.binds (slot 6) (slot 9) (slot 12) 13

variable {M : Type} [Ops M] [IsPA M]

def env (ρ : Fin 11 → M) (p : M) : Fin 11 → M :=
  Fin.cases p (fun i => val ρ (initial i.succ))

omit [IsPA M] in
private theorem original (ρ : Fin 11 → M) :
    (fun i => val ρ (initial i)) = env ρ (ρ 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem vacuous (ρ : Fin 11 → M) (u v : M) :
    sat (ext v (ext u (env ρ (ρ 0)))) binds := by
  rw [binds,Signs.binds,LaverReflection.both,sat_and,sat_suffix]
  refine ⟨drops_start _,?_⟩
  intro j l
  change (num 0 : M) = add j (S l) → _
  intro h
  have pos : lt j (add j (S l)) := lt_of_add_pos j l
  rw [← h] at pos
  exact (not_lt_zero _ pos).elim

/-- The only assumption at another trial is an actual assignment
and an interpretation of its positive signs. Its reading covers all
set codes p at that assignment. There is no arithmetic-truth premise. -/
def AtTrials : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 11 → N),
    SatCtx ρ (ordinaryCtx Signs.truth) → ∀ u, sat (ext u (env ρ (ρ 0))) trialAt →
    ∃ v, sat (ext v (ext u (env ρ (ρ 0)))) legal ∧
      ∃ R : Translate.Internal.Reading N, Translate.Internal.Laws R ∧
        Translate.Internal.Coded R ∧
          ∀ p, R.closed p ↔ sat (ext v (ext u (env ρ p))) positive

theorem transfer (trials : AtTrials) :
    Proof (A.Outer.truth input (.num 0) :: ordinaryCtx Signs.truth) Uniform := by
  apply I.consequence
  intro N _ _ ρ hs
  have ctx : SatCtx ρ (ordinaryCtx Signs.truth) := fun _ h => hs _ (.tail _ h)
  have t : sat ρ (A.Outer.truth input (.num 0)) := hs _ (.head _)
  have ord : sat ρ (A.Outer.bin Translate.ordinary input (.var 0)) :=
    ctx _ (.tail _ (.tail _ (.head _)))
  rw [Translate.Internal.truthAt] at t
  rw [Lines.binary] at ord
  rw [Uniform,sat_sub,original]
  change sat (env ρ (ρ 0)) (.all (.imp trialAt (.ex (.and binds (.and legal positive)))))
  intro u hu
  obtain ⟨v,hv,R,L,hd,hp⟩ := trials N ρ ctx u hu
  have yes := (Translate.Internal.satisfaction L hd.defined ord).mpr t
  exact (sat_ex ..).mpr ⟨v,(sat_and ..).mpr ⟨vacuous ρ u v,
    (sat_and ..).mpr ⟨hv,(hp (ρ 0)).mp yes⟩⟩⟩

def Chosen : Prop := Translate.Internal.Realizes (ordinaryCtx Signs.truth) (lifted Signs.truth)

theorem ordinaryStart (current : Chosen) (trials : AtTrials) :
    Proof (ordinaryCtx Signs.truth) (Block.beginBlock Endpoint.block).lift.lift :=
  beginOrdinary ((Proof.intro (transfer trials)).mp
    (ordinaryTruth Signs.truth (Translate.Internal.Realizes.interprets current)))

theorem beginning (current : Chosen) (trials : AtTrials) (fixed : PeriodStart) :
    Proof (semanticCtx Signs.truth) (Block.beginBlock Endpoint.block) :=
  casesAt Signs.truth _ (ordinaryStart current trials) fixed

theorem useAtH5 (current : Chosen) (trials : AtTrials) (fixed : PeriodStart)
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) : Endpoint.r.Read :=
  read (beginning current trials fixed) one

#check transfer
#print axioms transfer
#check ordinaryStart
#print axioms ordinaryStart
#check useAtH5
#print axioms useAtH5

end LTF.I.EndUse

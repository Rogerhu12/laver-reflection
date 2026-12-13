import LTF.LA2.Terminal
import LTF.LA2.Reflexivity

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.Endpoint
open LTF.I.Lines (suffix valid active)

set_option maxRecDepth 4096

def broken (p : Form 7) : Form 7 :=
  .and (I.Lines.table p).prior
    (.and (I.Lines.table p).logic (.neg (valid p)))

def failure := broken r.truth

variable {M : Type} [Ops M] [IsPA M]

private theorem logicalAt (σ : Fin 6 → M) (tail : sat (ext (num tape) σ) suffix)
    (p : Form 7) : sat (ext (num tape) σ) (I.Lines.table p).logic := by
  change sat _ (.and active (I.Instruction.logical (.var 0)))
  rw [sat_and,active,sat_and,sat_ex]
  refine ⟨⟨tail,num out,scanAt σ⟩,?_⟩
  simp only [I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat]
  exact ⟨num 5,pair (num 0) (num 0),B.HeadCheck.small (i := 5) (by decide),
    num out,num 0,wire⟩

private theorem witness (p : Form 7) (σ : Fin 6 → M)
    (tail : sat (ext (num tape) σ) suffix)
    (no : ¬ sat (ext (num out) σ) p) :
    sat (ext (num tape) σ) (broken p) := by
  rw [broken,sat_and,sat_and,sat]
  refine ⟨?_,logicalAt σ tail p,?_⟩
  · rw [wire] at tail ⊢
    exact before σ _ tail p
  · intro v
    exact no ((I.sat_skip σ (num tape) (num out) p).mp (v tail (num out) (scanAt σ)))

theorem firstFailure (σ : Fin 6 → M) (tail : sat (ext (num tape) σ) suffix) :
    sat (ext (num tape) σ) failure :=
  witness r.truth σ tail (refute (ext (num out) σ) codeEq)

private theorem specializeAt (f : Form 7)
    (h : ∀ (K : Type) [Ops K] [IsPA K] (σ : Fin 6 → K),
      sat (ext (num tape) σ) suffix → sat (ext (num tape) σ) f) :
    Proof [] (.imp endsInRefl (f.inst (.num tape))) := by
  apply I.consequence
  intro N o a σ _
  rw [sat,endsInRefl,sat_inst,sat_inst]
  exact h N σ

theorem terminalFailure : Proof [] (.imp endsInRefl (failure.inst (.num tape))) :=
  specializeAt failure (by intro K ops pa σ; exact firstFailure σ)

private theorem forbid (u : I.Lines.Reading) (h : u.Logical)
    (test : Proof [] (.imp endsInRefl ((broken u.truth).inst (.num tape)))) :
    Proof u.plan.localCtx (.neg endsInRefl) := by
  apply I.consequence
  intro N o a σ g
  rw [sat]
  intro last
  have t := (sat_inst ..).mp (sound test σ last)
  rw [broken,sat_and,sat_and,sat] at t
  have ctx : SatCtx (ext (num tape) σ) u.context := ((raise_iff _).mpr g).cons t.1
  exact t.2.2 (soundCtx h _ ctx t.2.1)

theorem necessary (h : r.Logical) : Proof r.plan.localCtx (.neg endsInRefl) :=
  forbid r h terminalFailure

#print axioms terminalFailure
#print axioms firstFailure
#print axioms necessary
end LTF.LA2

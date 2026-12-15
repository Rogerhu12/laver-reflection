import LTF.DESCENT.Soundness

/-! Returning to the original sequents. A separate interpretation is
used to rule out a failed final trial. There is no map asserting that
a union or power set in that interpretation has a bottom H6 name. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.I.References (Checked)
open LTF.H6.Pieces.ZF (Case)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M : Type} [Ops M] [IsPA M]

/-- Slots of τ are the original trial, count, proof, assignment, block. -/
def Given (τ : Fin 5 → M) (x q : M) :=
  sat (ext q (ext x τ)) (A.Outer.instanceGraph (.var 6) (.var 5) (.var 1)) ∧
  sat (ext x (ext q Fin.elim0)) I.fixedBackend.translate

def Answers {X : Type} (L : World M X) (τ : Fin 5 → M) :=
  ∀ x q, Given τ x q → L.Valid q → sat τ I.datum.hit

/-- The raw data can depend on the host, but are chosen once for its
entire proof. The bounded arithmetic readout concerns translated
instances only. It is independent of the proof predicate. -/
def Realization (τ : Fin 5 → M) :=
  ∃ (α β : Type) (r : α → α → Prop) (s : β → β → Prop)
    (D : G.Level r) (F : G.Level s) (j : α → β) (A : G.Adj D F j)
    (L : World M D.World) (U : World M F.World),
    Slices A L U ∧ L.Instances (τ 2) ∧ Answers L τ

def tail (ρ : Fin 6 → M) : Fin 5 → M := fun i => ρ i.succ

theorem acceptedOutput (ρ : Fin 6 → M) (ctx : SatCtx ρ (Time.localCtx r.plan)) :
    ∃ x q, Given (tail ρ) x q ∧ Checked (ρ 3) q := by
  have acc : sat ρ I.datum.accepted.lift.lift.lift := ctx _ (.tail _ (.tail _ (.head _)))
  simp only [Form.lift,sat_sub] at acc
  let env : Fin 3 → M := fun i => ρ i.succ.succ.succ
  have h : sat env (A.Outer.checked I.fixedBackend (.var 2) (.var 1) (.var 0)) :=
    ((sat_and ..).mp acc).2
  rw [A.Outer.checked,sat_ex] at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨q,hq⟩ := (sat_ex ..).mp hx
  rw [sat_and,sat_and,I.Lines.binary,I.Lines.binary] at hq
  refine ⟨x,q,⟨?_,hq.2.1⟩,hq.2.2⟩
  have raw := hq.1
  rw [A.Model.sat_instanceGraph] at raw ⊢
  exact raw

theorem miss (ρ : Fin 6 → M) (ctx : SatCtx ρ (Time.localCtx r.plan)) :
    ¬ sat (tail ρ) I.datum.hit := by
  have f := soundCtx (Time.finalAt r.plan) ρ ctx
  have eq : ρ = ext (ρ 0) (tail ρ) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [eq,sat_lift,F.Internal.Triple.finalAt,sat_and,
    F.Internal.Triple.batch,sat_and,sat_and] at f
  exact f.2.1.2

theorem refute (ρ : Fin 6 → M) (ctx : SatCtx ρ (Time.localCtx r.plan))
    (proof : Realization (tail ρ)) : False := by
  obtain ⟨x,q,given,ok⟩ := acceptedOutput ρ ctx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,data,inst,read⟩ := proof
  exact miss ρ ctx (read _ _ given (data.sound inst ok))

def Need (ρ : Fin 6 → M) (z q : M) :=
  SatCtx (ext (cell z q) ρ) Pieces.ctx ∧ inside ρ z q ∧ Checked (cell z q) q ∧
    (∃ b, Kind b ∧ Runs b (pair z q) (num 1)) ∧ ¬ Pieces.Good q

def Supply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q : N),
    Need ρ z q → Realization (tail ρ)

theorem original (supply : Supply) {b : B.Raw.A} (k : Kind b) : Case b := by
  apply (oneRow b).mpr
  intro N _ _ ρ z q ctx seen chk test
  apply Classical.byContradiction
  intro bad
  have loc : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => ctx _ (.tail _ (.tail _ h))
  exact refute ρ loc (supply N ρ z q
    ⟨ctx,interior k ctx seen test,chk,⟨b,k,test⟩,bad⟩)

theorem line (supply : Supply) : Pieces.Origin (I.Instruction.zf (.var 0)) :=
  Pieces.ZF.line (original supply .unions) (original supply .powers)
    (original supply .sep) (original supply .repl)

end LTF.DESCENT

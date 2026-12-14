import LTF.TOP2.LanguageMergeStream
import LTF.TOP2.LanguageChosen

/-!
# The first five sequents and the table inputs after taking classes

All six names are chosen before the width. The original history
construction works with any surjective atomic reading, so it uses
the projected rows directly. The raw equation still concerns W,
the value of the fourth of the five fixed terms.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3.Command.Heredity.Expiry (Added)
open LTF.B (Fm)
open FullInput (retained)
open Compile (eval)
open Fixed (batch context five atFive retainedAt)
variable {Γ : Context 8}

def labelsAt (w : Form 9) (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    ∃ (A : Type) (π : N → A) (r : A → A → Prop),
      Atoms (signal w ρ) π r ∧ G.Rows r ∧ ∃ z, ∀ x, ¬ r x z

private theorem pick (w : Form 9) (φ : Nat → Term 8) (s : labelsAt w Γ) :
    Proof Γ (hide 8 6 (batch w φ)) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨_,_,_,A,rows,empty⟩ := s N ρ ctx
  let R := reading w (φ 4) ρ A
  obtain ⟨h,K,hist⟩ := R.adjoinHistory (ρ 0) empty (TOP3.Critical.adjoin rows)
  obtain ⟨k,last,label⟩ := hist.last
  let x := eval φ ρ
  let σ := ext (x 5) (ext (x 4) (ext (x 3) (ext (x 2) (ext (x 1) (ext k ρ)))))
  simp only [hide,sat_ex]
  refine ⟨k,x 1,x 2,x 3,x 4,x 5,(sat_and ..).mpr ⟨?_,Fixed.insert φ ρ k⟩⟩
  exact (R.name_iff σ (K := K) rfl label).mpr ⟨h,last,hist⟩

theorem start (w : Form 9) (φ : Nat → Term 8) (s : labelsAt w Γ) : Fixed.Start w φ Γ := by
  have h : Proof (context w φ Γ) (batch w φ) := .here _ _
  unfold batch at h
  refine ⟨pick w φ s,FullInput.labels w (φ 4),?_,h.fst,?_⟩
  · apply I.consequence
    intro N _ _ σ ctx
    have chosen := (atFive φ σ).mp (soundCtx h.snd σ ctx)
    have eq : val (env 6 σ) (φ 4) = σ 1 := chosen.2.2.2.1
    apply (Rows.atUn 6 σ (levels w (φ 4)).raw 1).mpr
    rw [← eq]
    exact raw w (φ 4) (env 6 σ)
  apply I.consequence
  intro N _ _ σ ctx
  obtain ⟨_,π,_,A,_⟩ := s N (env 6 σ) (retainedAt (w := w) (φ := φ) (Γ := Γ) ctx)
  let R := reading w (φ 4) (env 6 σ) A
  exact R.natAt σ (π ∘ names σ) rfl (fun _ => rfl) (soundCtx h.fst σ ctx)

variable (ss rs ps more : List Fm) {cost : Nat}
  (closed : ∀ a ∈ more, ∀ i, a.free i = false) (paid : Added.Paid more cost)
include closed paid

theorem firstFive (φ : Nat → Term 8) : Fixed.Start (output ss rs ps more) φ retained := by
  apply start
  intro N _ _ ρ ctx
  have bad := TrialLower.badAt ρ (fun _ h => ctx _ (.tail _ h)) (ctx _ (.head _))
  obtain ⟨t,L,_,empty,_⟩ := atBad ss rs ps more closed paid ρ bad
  exact ⟨L.World,L.cls ∘ Equalities.obj t,L.mem,L.atoms (Equalities.atoms t),L.operations,empty⟩

theorem input (c : Term 8) {Δ : Context 14}
    (keep : ∀ p ∈ Top.raised retained 6, p ∈ Δ) :
    Interface.InputOfTests (levels (output ss rs ps more) c) Δ := by
  intro N _ _ σ ctx
  have old : SatCtx (env 6 σ) retained :=
    Interface.Typed.raisedSat 6 σ (fun _ h => ctx _ (keep _ h))
  have bad := TrialLower.badAt (env 6 σ) (fun _ h => old _ (.tail _ h)) (old _ (.head _))
  obtain ⟨t,L,_,_,pay,_⟩ := atBad ss rs ps more closed paid (env 6 σ) bad
  exact ⟨L.World,L.mem,⟨L.reading (Equalities.atoms t) c⟩,tables pay⟩

theorem sequent (c : Term 8) :
    Proof retained (Top.part (levels (output ss rs ps more) c) 0 FullInput.Nested.sentence) := by
  apply I.consequence
  intro N _ _ ρ ctx
  have bad := TrialLower.badAt ρ (fun _ h => ctx _ (.tail _ h)) (ctx _ (.head _))
  obtain ⟨t,L,h,_⟩ := atBad ss rs ps more closed paid ρ bad
  let R := L.reading (Equalities.atoms t) c
  have read := R.part FullInput.Nested.sentence ρ
    (fun i => L.cls (Equalities.obj t (ρ (TOP3.Reading.index 0 i)))) rfl (fun _ => rfl)
  exact (read.trans FullInput.Nested.holdsSentence).mpr h

#print axioms start
#print axioms firstFive
#print axioms input
#print axioms sequent
end LTF.TOP2.Branch.Merge

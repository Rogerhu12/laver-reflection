import LTF.TOP2.LanguageFixed
import LTF.TOP2.LanguageUniform
import LTF.TOP2.LanguageUpper
import LTF.TOP3.BuildHistory
import LTF.TOP3.Tower

/-!
# The first seventeen sequents on one graded branch

The first cut consists only of the numerical history and five equations.
Its existence, the raw equation and the natural-number test already hold
under the retained failures. A common positive address in the same PA
model supplies the two limits, both stages and the original graph. It
can come from different trial parameters.

The table choice follows at every internal width on those same names.
Agreement at that cut and the critical run remain separate obligations.
-/
namespace LTF.TOP2.Branch.Fixed
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open Compile (eval)
variable {M : Type} [Ops M] [IsPA M] {Γ : Context 8}

def batch (w : Form 9) (φ : Nat → Term 8) : Form 14 :=
  .and (Top.name (levels w (φ 4))) (five φ)

def context (w : Form 9) (φ : Nat → Term 8) (Γ : Context 8) :=
  batch w φ :: Top.raised Γ 6

def Support (w : Form 9) (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    ∃ t : Traced (signal w ρ) Equalities,
      G.Rows (Equalities.mem t) ∧ ∃ z, ∀ x, ¬ Equalities.mem t x z

theorem select (w : Form 9) (φ : Nat → Term 8) (s : Support w Γ) :
    Proof Γ (hide 8 6 (batch w φ)) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨t,rows,empty⟩ := s N ρ ctx
  let R := reading w (φ 4) ρ (Equalities.atoms t)
  obtain ⟨h,K,hist⟩ := R.adjoinHistory (ρ 0) empty (TOP3.Critical.adjoin rows)
  obtain ⟨k,last,label⟩ := hist.last
  let x := eval φ ρ
  let σ := ext (x 5) (ext (x 4) (ext (x 3) (ext (x 2) (ext (x 1) (ext k ρ)))))
  simp only [hide,sat_ex]
  refine ⟨k,x 1,x 2,x 3,x 4,x 5,(sat_and ..).mpr ⟨?_,insert φ ρ k⟩⟩
  exact (R.name_iff σ (K := K) rfl label).mpr ⟨h,last,hist⟩

omit [IsPA M] in
theorem retainedAt {w : Form 9} {φ : Nat → Term 8} {σ : Fin 14 → M}
    (ctx : SatCtx σ (context w φ Γ)) : SatCtx (env 6 σ) Γ :=
  Interface.Typed.raisedSat 6 σ (fun _ h => ctx _ (.tail _ h))

structure Start (w : Form 9) (φ : Nat → Term 8) (Γ : Context 8) : Prop where
  choose : Proof Γ (hide 8 6 (batch w φ))
  labels : Proof (context w φ Γ) (Top.domain (levels w (φ 4)))
  boundary : Proof (context w φ Γ) (Rows.un 6 (levels w (φ 4)).raw 1)
  history : Proof (context w φ Γ) (Top.name (levels w (φ 4)))
  natural : Proof (context w φ Γ) (Top.natK (levels w (φ 4)))

theorem start (w : Form 9) (φ : Nat → Term 8) (s : Support w Γ) : Start w φ Γ := by
  have h : Proof (context w φ Γ) (batch w φ) := .here _ _
  unfold batch at h
  refine ⟨select w φ s,FullInput.labels w (φ 4),?_,h.fst,?_⟩
  · apply I.consequence
    intro N _ _ σ ctx
    have pick := (atFive φ σ).mp (soundCtx h.snd σ ctx)
    have eq : val (env 6 σ) (φ 4) = σ 1 := pick.2.2.2.1
    apply (Rows.atUn 6 σ (levels w (φ 4)).raw 1).mpr
    rw [← eq]
    exact raw w (φ 4) (env 6 σ)
  apply I.consequence
  intro N _ _ σ ctx
  obtain ⟨t,_⟩ := s N (env 6 σ) (retainedAt (w := w) (φ := φ) (Γ := Γ) ctx)
  let R := reading w (φ 4) (env 6 σ) (Equalities.atoms t)
  exact R.natAt σ (Equalities.obj t ∘ names σ) rfl (fun _ => rfl) (soundCtx h.fst σ ctx)

structure Front (w : Form 9) (φ : Nat → Term 8) (Γ : Context 8) : Prop extends Start w φ Γ where
  ranks : Proof (context w φ Γ) (eight (levels w (φ 4)))
  tables : Interface.Components (levels w (φ 4)) (context w φ Γ)

theorem build {w : Form 9} {φ : Nat → Term 8} (front : Front w φ Γ)
    (agreement : Proof (Interface.selected (levels w (φ 4)) (context w φ Γ))
      (Top.agrees (levels w (φ 4))))
    (run : Top.RunProof (levels w (φ 4)) (context w φ Γ)) :
    Top.Construction (levels w (φ 4)) Γ := by
  have h := front.ranks
  unfold eight at h
  exact ⟨batch w φ,front.choose,front.labels,front.boundary,front.history,front.natural,
    h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,h.snd.snd.snd.snd.fst,
    h.snd.snd.snd.snd.snd.fst,h.snd.snd.snd.snd.snd.snd.snd,
    Interface.tableProof front.tables agreement,run⟩

#print axioms select
#print axioms start
#print axioms build
end LTF.TOP2.Branch.Fixed

namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.B (Fm)
open LTF.TOP3.Command.Heredity.Expiry (extras stageCuts)
open Bill (program)
variable (ss rs ps : List Fm) {Γ : Context 8}

/-- The original history and five names without the common rank hypothesis. -/
theorem firstFive : Fixed.Start (wire ss rs ps) Fixed.origin retained := by
  apply Fixed.start
  intro N _ _ ρ ctx
  have bad := TrialLower.badAt ρ (fun _ h => ctx _ (.tail _ h)) (ctx _ (.head _))
  obtain ⟨t,_,_,rows,empty,_⟩ :=
    stageCuts (tableMatrices ++ (diagonal.body :: ss)) rs (tests ps) ρ bad
  exact ⟨t,rows,empty⟩

theorem firstSeventeen (yes : Proof Γ (hit ss rs ps)) :
    Fixed.Front (wire ss rs ps) Fixed.origin Γ := by
  have init : Fixed.Start (wire ss rs ps) Fixed.origin Γ := by
    apply Fixed.start
    intro N _ _ ρ ctx
    obtain ⟨t,rows,empty,_⟩ := readHit ss rs ps ρ (soundCtx yes ρ ctx)
    exact ⟨t,rows,empty⟩
  let w := wire ss rs ps
  let Δ := Fixed.context w Fixed.origin Γ
  have rank : Proof Δ (Fixed.eight (levels w (Fixed.origin 4))) := by
    apply I.consequence
    intro N _ _ σ ctx
    have h := soundCtx yes (env 6 σ) (Fixed.retainedAt (w := w) (φ := Fixed.origin) (Γ := Γ) ctx)
    obtain ⟨_,_,_,s⟩ := readHit ss rs ps (env 6 σ) h
    have cut : sat σ (Fixed.batch w Fixed.origin) := ctx _ (.head _)
    exact Fixed.atNames w Fixed.origin σ ((sat_and ..).mp cut).2 s
  refine ⟨init,rank,?_⟩
  unfold Fixed.eight at rank
  exact tablesOfLimits (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras (Fixed.origin 4)
    (scheduled (diagonal.body :: ss) rs)
    rank.fst rank.snd.fst rank.snd.snd.snd.snd.fst rank.snd.snd.snd.snd.snd.fst

/-- A single positive choice at any parameters of this PA model
suffices. The actual numerical history is rebuilt at the active m. -/
theorem atAnyTrial
    (somewhere : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ retained →
      ∃ τ : Fin 8 → N, sat τ (hit ss rs ps)) :
    Fixed.Front (wire ss rs ps) Fixed.origin retained := by
  apply firstSeventeen ss rs ps
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨τ,h⟩ := somewhere N ρ ctx
  have bad := TrialLower.badAt ρ (fun _ a => ctx _ (.tail _ a)) (ctx _ (.head _))
  have positive := (atHit ss rs ps τ).mp h
  have eq : signal (wire ss rs ps) τ = signal (wire ss rs ps) ρ :=
    Bill.reuse (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras positive bad
  apply (atHit ss rs ps ρ).mpr
  exact (congrFun eq _).mp positive

#print axioms firstFive
#print axioms firstSeventeen
#print axioms atAnyTrial
end LTF.TOP2.Branch.FullInput

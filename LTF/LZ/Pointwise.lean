import LTF.LZ.Criterion

/-! The exact sign test inside PA, at an individual internal suffix.
Every premise in the frame is retained and the exclusions are formulas. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.F.Internal (skip)
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

def clearAt : Form 8 := .and (.neg (occurrence .ext))
  (.and (.neg (occurrence .power)) (.neg (occurrence .infinity)))

namespace Pointwise

private theorem forbid {Γ : Context 8} {p : Form 8} {z : B.ZAx}
    (bad : Proof (literal z :: src :: raiseCtx Γ) (.neg p.lift)) :
    Proof Γ (.imp p (.neg (occurrence z))) := by
  apply I.consequence
  intro M _ _ σ ctx yes existsZ
  unfold occurrence at existsZ
  obtain ⟨o,ho⟩ := (sat_ex ..).mp existsZ
  obtain ⟨hs,hl⟩ := (sat_and ..).mp ho
  have full := (((raise_iff o).mpr ctx).cons hs).cons hl
  exact soundCtx bad _ full ((sat_lift ..).mpr yes)

private theorem first {n : Nat} {Γ : Context n} {p e f g : Form n}
    (a : Proof Γ (.imp p e)) (b : Proof Γ (.imp p f)) (c : Proof Γ (.imp p g)) :
    Proof Γ (.imp p (.and e (.and f g))) :=
  .intro (.pair ((a.more _).mp (.here _ _))
    (.pair ((b.more _).mp (.here _ _)) ((c.more _).mp (.here _ _))))

theorem forward : Proof (frame r) (.imp (skip r.truth) clearAt) :=
  first (forbid (Γ := frame r) (p := skip r.truth) (z := .ext) notExt)
    (forbid (Γ := frame r) (p := skip r.truth) (z := .power) notPower)
    (forbid (Γ := frame r) (p := skip r.truth) (z := .infinity) notInfinity)

private def Step (Γ : Context 8) (p : Form 8) (a : B.Raw.A) :=
  Proof (test a :: src :: raiseCtx Γ) p.lift

private theorem join {Γ : Context 8} {p : Form 8} {a b : B.Raw.A}
    (left : Step Γ p a) (right : Step Γ p b) : Step Γ p (eitherA a b) := by
  unfold Step
  apply I.consequence
  intro M _ _ ρ h
  have rest : SatCtx ρ (src :: raiseCtx Γ) := fun _ hi => h _ (.tail _ hi)
  have e : sat ρ (test (eitherA a b)) := h _ (.head _)
  rw [test,satGraph] at e
  rcases runEither (a := a) (b := b) e with ha|hb
  · exact soundCtx left ρ (rest.cons ((satGraph ..).mpr ha))
  · exact soundCtx right ρ (rest.cons ((satGraph ..).mpr hb))

private theorem dead {Γ : Context 8} {c p : Form 8} (z : B.ZAx)
    (exclude : Proof [c] (.neg (occurrence z))) :
    Step Γ (.imp c p) (fixed z) := by
  unfold Step
  apply I.consequence
  intro M _ _ σ ctx
  have e : sat σ (test (fixed z)) := ctx _ (.head _)
  rw [test,satGraph,valPair] at e
  obtain ⟨v,hv,he⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons z.code z.form.code)) e
  have eq := (runId hv).symm.trans (runLit he)
  rw [numCons] at eq
  have hl : sat σ (literal z) := by
    rw [literal,sat_and]
    exact pair_inj eq
  have hs : sat σ src := ctx _ (.tail _ (.head _))
  let ρ := fun i : Fin 8 => σ i.succ
  have η : ext (σ 0) ρ = σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [← η,sat_lift,sat]
  intro hc
  have nil : SatCtx ρ [] := by simp [SatCtx]
  apply False.elim
  apply soundCtx exclude ρ (nil.cons hc)
  apply (sat_ex ..).mpr
  refine ⟨σ 0,?_⟩
  rw [η,sat_and]
  exact ⟨hs,hl⟩

private theorem live {a : B.Raw.A} (yes : CaseOf r a) :
    Step (frame r) (.imp clearAt (skip r.truth)) a := by
  unfold CaseOf at yes
  unfold Step
  change Proof _ (.imp clearAt.lift (skip r.truth).lift)
  exact .intro (yes.more _)

private theorem read {Γ : Context 8} {p : Form 8}
    (trace : Proof Γ checked) (allSteps : Step Γ p B.Raw.zf) : Proof Γ p := by
  apply Proof.exE trace
  have inp := Proof.here (.and src (test B.Raw.zf)) (raiseCtx Γ)
  unfold Step at allSteps
  exact (((Proof.intro (Proof.intro allSteps)).more _).mp inp.fst).mp inp.snd

theorem reverse : Proof (frame r) (.imp clearAt (skip r.truth)) := by
  have tests : Proof [clearAt] (.and (.neg (occurrence .ext))
      (.and (.neg (occurrence .power)) (.neg (occurrence .infinity)))) := .here _ _
  have empty : CaseOf r (fixed .empty) := fromLiteral emptySet
  have pair : CaseOf r (fixed .pair) := fromLiteral pairing
  have union : CaseOf r (fixed .union) := fromLiteral unionSet
  have found : CaseOf r (fixed .foundation) := fromLiteral foundation
  have sep : CaseOf r (scheme 7 sepA) := fromBody sepCase
  have repl : CaseOf r (scheme 8 replA) := fromBody replCase
  have ex : Step (frame r) (.imp clearAt (skip r.truth)) (fixed .ext) := dead .ext tests.fst
  exact read (checkedAt r)
    (join ex (join (live empty) (join (live pair) (join (live union)
      (join (dead .power tests.snd.fst) (join (dead .infinity tests.snd.snd)
        (join (live found) (join (live sep) (live repl)))))))))

end Pointwise

theorem pointwise : Proof (frame r) (.iff (skip r.truth) clearAt) :=
  .pair Pointwise.forward Pointwise.reverse

#print axioms pointwise
end LTF.LZ

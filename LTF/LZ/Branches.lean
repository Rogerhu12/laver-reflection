import LTF.LZ.Criterion

/-! Open a fixed certificate and retain the very same occurrence. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.F.Internal (skip)
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

namespace Pointwise

def Step (Γ : Context 8) (p : Form 9) (a : B.Raw.A) :=
  Proof (test a :: src :: raiseCtx Γ) p

private theorem join {Γ : Context 8} {p : Form 9} {a b : B.Raw.A}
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

private theorem dead {Γ : Context 8} {c : Form 8} {p : Form 9} (z : B.ZAx)
    (exclude : Proof [c] (.neg (occurrence z))) :
    Step Γ (.imp c.lift p) (fixed z) := by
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
  rw [sat]
  intro hc
  rw [← η,sat_lift] at hc
  have nil : SatCtx ρ [] := by simp [SatCtx]
  apply False.elim
  have denied := soundCtx exclude ρ (nil.cons hc)
  rw [sat,occurrence] at denied
  apply denied
  apply (sat_ex ..).mpr
  refine ⟨σ 0,?_⟩
  rw [η,sat_and]
  exact ⟨hs,hl⟩

private theorem live {u : I.Lines.Reading} {c : Form 8} {a : B.Raw.A}
    (yes : CaseOf u a) :
    Step (frame u) (.imp c.lift (skip u.truth).lift) a := by
  unfold CaseOf at yes
  unfold Step
  exact .intro (yes.more _)

private theorem read {Γ : Context 8} {p : Form 8}
    (trace : Proof Γ checked) (allSteps : Step Γ p.lift B.Raw.zf) : Proof Γ p := by
  apply Proof.exE trace
  have inp := Proof.here (.and src (test B.Raw.zf)) (raiseCtx Γ)
  unfold Step at allSteps
  exact (((Proof.intro (Proof.intro allSteps)).more _).mp inp.fst).mp inp.snd

theorem assemble (u : I.Lines.Reading) (c : Form 8)
    (ax : Proof [c] (.neg (occurrence .ext)))
    (pow : Proof [c] (.neg (occurrence .power)))
    (inf : Proof [c] (.neg (occurrence .infinity)))
    (emp : LiteralCase u .empty) (pairs : LiteralCase u .pair)
    (unions : LiteralCase u .union) (found : LiteralCase u .foundation)
    (sep : BodyCase u 7 sepA) (repl : BodyCase u 8 replA) :
    Proof (frame u) (.imp c (skip u.truth)) := by
  have cases : Step (frame u) (.imp c.lift (skip u.truth).lift) B.Raw.zf :=
    join (dead .ext ax)
      (join (live (fromLiteral emp))
        (join (live (fromLiteral pairs))
          (join (live (fromLiteral unions))
            (join (dead .power pow) (join (dead .infinity inf)
              (join (live (fromLiteral found))
                (join (live (fromBody sep)) (live (fromBody repl)))))))))
  exact read (p := .imp c (skip u.truth)) (checkedAt u) cases

#print axioms assemble
end Pointwise
end LTF.LZ

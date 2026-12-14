import LTF.TOP2.BranchJointFull
import LTF.TOP2.LanguageTrial
import LTF.TOP2.BranchWitnesses

/-!
# The original T13–T17 input on the graded branch

The seven matrices are inserted before forming the arithmetic program.
Thus the equality trace, the reading and all seven separation sentences
use one signal, including for nonstandard widths. The five fields
in Interface.Premises have only four remaining obligations here since
every label belongs to the upper domain.

The final implication keeps the six names in their original order.
It proves neither the four rank assertions nor T18 agreement.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.L1
open LTF.L1.Rows (env atUn)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3.Command.Heredity.Expiry (fullEntries extras stageCuts)
open LTF.TOP2.Branch.Bill (queries flatten program)
variable {M : Type} [Ops M] [IsPA M]

/-- Keep the other separation and replacement requests in this very list. -/
def axiomsAt (ss rs : List Fm) : List ZAx :=
  fullEntries (queries (flatten :: (tableMatrices ++ ss))) rs

def stream (ss rs ps : List Fm) : Form 9 :=
  readF (program (axiomsAt ss rs) ps extras)

theorem scheduled (ss rs : List Fm) {q : Fm} (h : q ∈ tableMatrices) :
    ZAx.sep q ∈ axiomsAt ss rs := by
  have inner : q ∈ flatten :: (tableMatrices ++ ss) :=
    .tail _ (List.mem_append_left ss h)
  have test : q ∈ queries (flatten :: (tableMatrices ++ ss)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ inner)))))
  exact .tail _ (.tail _ (.tail _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨q,test,rfl⟩)))))

/-- The same branch still carries the other requests in the program. -/
theorem atBranch (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ t : Traced (signal (stream ss rs ps) ρ) Equalities,
      TableSeparation (Equalities.mem t) ∧
      Traced (signal (stream ss rs ps) ρ) (Bill.Evidence (axiomsAt ss rs) ps) := by
  obtain ⟨t,_,_,_,_,_,valid,evidence⟩ := stageCuts (tableMatrices ++ ss) rs ps ρ bad
  exact ⟨t,fun q h => valid (ZAx.sep q) (scheduled ss rs h),evidence⟩

/-- The failed trial belongs to the original eight slots. -/
def retained : Context 8 := TrialLower.retained :: H6.Pieces.selected

theorem input (ss rs ps : List Fm) (c : Term 8) {Δ : Context 14}
    (keep : ∀ p ∈ Top.raised retained 6, p ∈ Δ) :
    Interface.InputOfTests (levels (stream ss rs ps) c) Δ := by
  intro N _ _ σ ctx
  have rest : SatCtx σ (Top.raised retained 6) := fun p h => ctx p (keep p h)
  have old : SatCtx (env 6 σ) retained := Interface.Typed.raisedSat 6 σ rest
  have bad := TrialLower.badAt (env 6 σ) (fun p h => old p (.tail _ h)) (old _ (.head _))
  obtain ⟨t,sep,_⟩ := atBranch ss rs ps (env 6 σ) bad
  exact ⟨Equalities.World t,Equalities.mem t,
    ⟨reading (stream ss rs ps) c (env 6 σ) (Equalities.atoms t)⟩,sep⟩

theorem labels (w : Form 9) (c : Term 8) {Δ : Context 14} :
    Proof Δ (Top.domain (levels w c)) := by
  apply I.consequence
  intro N _ _ σ _
  simp only [Top.domain,sat_and,atUn 6]
  exact ⟨atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..⟩

/-- These four premises concern the very same l,r,V,W that the
fourteen-slot context supplied before the width was introduced. -/
theorem components (ss rs ps : List Fm) (c : Term 8) {Δ : Context 14}
    (keep : ∀ p ∈ Top.raised retained 6, p ∈ Δ)
    (left : Proof Δ (Top.leftLimit (levels (stream ss rs ps) c)))
    (right : Proof Δ (Top.rightLimit (levels (stream ss rs ps) c)))
    (source : Proof Δ (Top.sourceRank (levels (stream ss rs ps) c)))
    (target : Proof Δ (Top.targetRank (levels (stream ss rs ps) c))) :
    Interface.Components (levels (stream ss rs ps) c) Δ :=
  Interface.componentsOfTests (input ss rs ps c keep)
    ⟨labels _ _,left,right,source,target⟩

/-- In the five-term choice the boundary term is exactly slot 4, W.
The original K is unchanged by Witnesses.first. -/
theorem atChosen (ss rs ps : List Fm) (φ : Nat → Term 8) :
    Interface.InputOfTests (Witnesses.display (stream ss rs ps) φ)
      (Witnesses.chosen φ retained) :=
  input ss rs ps (Witnesses.terms φ 4) (fun _ h => .tail _ h)

theorem atRoot (ss rs ps : List Fm) (φ : Nat → Term 8)
    (root : Witnesses.Root (stream ss rs ps) φ retained) :
    Interface.Components (Witnesses.display (stream ss rs ps) φ)
      (Witnesses.chosen φ retained) :=
  Interface.componentsOfTests (atChosen ss rs ps φ) (Witnesses.premises root)

/-- The four antecedents are outside the quantifier over internal widths.
The conclusion chooses F,S,T in the original order. -/
def conditional (a : I.Levels) : Form 14 :=
  .imp (Top.leftLimit a) (.imp (Top.rightLimit a)
    (.imp (Top.sourceRank a) (.imp (Top.targetRank a)
      (.all (.imp (Top.width a) (hide 15 3 (Interface.cut a)))))))

theorem guarded (ss rs ps : List Fm) (c : Term 8) :
    Proof (Top.raised retained 6) (conditional (levels (stream ss rs ps) c)) := by
  let a := levels (stream ss rs ps) c
  let Δ := Top.targetRank a :: Top.sourceRank a :: Top.rightLimit a ::
    Top.leftLimit a :: Top.raised retained 6
  have h : Interface.Components a Δ := components ss rs ps c (Δ := Δ)
    (fun _ p => .tail _ (.tail _ (.tail _ (.tail _ p))))
    (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))
    (.hyp (.tail _ (.tail _ (.head _))))
    (.hyp (.tail _ (.head _)))
    (.hyp (.head _))
  exact .intro (.intro (.intro (.intro (.gen (.intro h.choose)))))

theorem selected (ss rs ps : List Fm) (φ : Nat → Term 8) :
    Proof retained (hide 8 6 (.and (Witnesses.select (Witnesses.terms φ))
      (conditional (Witnesses.display (stream ss rs ps) φ)))) :=
  Top.mapHidden 6 (Witnesses.available (Witnesses.terms φ))
    (.pair (.here _ _) ((guarded ss rs ps (Witnesses.terms φ 4)).more _))

#print axioms scheduled
#print axioms atBranch
#print axioms input
#print axioms components
#print axioms atChosen
#print axioms atRoot
#print axioms guarded
#print axioms selected
end LTF.TOP2.Branch.FullInput

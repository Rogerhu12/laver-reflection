import LTF.HUGE.Fixed
import LTF.B.Subst
import LTF.B.ZF

/-! Ordinary first-order formulas for the two finite proofs. Each
formula is connected by a code equality to the checker used in PA.
The object-language numeral scheme remains disabled throughout. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF orF iffF exF span)
open LTF.B.FromTape.Source
open LTF.EXPORT.SchemeCode
open LTF.EXPORT.SchemeCode.Reify
open LaverReflection (N)
open LTF.HUGE.Rows LTF.HUGE.Finite

def E : Fm := body
def Hn : Fm := (syntaxKit.hugeScheme (n := N 0) () (N 1)).val
def AC : Fm := (syntaxKit.axiomChoice (N 0)).val

structure Coded (a : Fm) (k : Nat) : Prop where
  eq : a.code = k

theorem template {p : LaverReflection.Z} (s : Exact p) (i : LaverReflection.T) :
    Coded (s i).val (closedCode (p i)) := by
  refine ⟨(s i).property.trans ?_⟩
  exact (read_correct (M := Nat) (p i 0)).symm

private theorem eExact : Coded E (embeddings : SchemeData Nat).body :=
  template embeddingFormula (N 1)
private theorem hExact : Coded Hn (measures : SchemeData Nat).body :=
  template (p := huge (N 0)) (syntaxKit.hugeScheme (n := N 0) ()) (N 1)
private theorem acExact : Coded AC ac :=
  template (p := Transfer.choiceZ) syntaxKit.axiomChoice (N 0)

theorem eCode : E.code = (embeddings : SchemeData Nat).body := eExact.eq
theorem hCode : Hn.code = (measures : SchemeData Nat).body := hExact.eq
theorem choiceCode : AC.code = (ac : Nat) := acExact.eq

def succ (y x : Nat) : Fm :=
  .all 2 (iffF (.mem 2 x) (orF (.mem 2 y) (.eq 2 y)))

def before (x y : Nat) (a : Fm) : Fm := exF x (andF (succ y x) a)

def seedClaim : Fm := .imp (succ 1 0) (.imp E Hn)
def collapseClaim : Fm := .imp (before 1 0 (before 0 1 Hn)) E

theorem impCode (a b : Fm) : (Fm.imp a b).code = impS a.code b.code := rfl
theorem negCode (a : Fm) : (Fm.neg a).code = negS a.code := rfl
theorem allCode (x : Nat) (a : Fm) : (Fm.all x a).code = allS x a.code := rfl
theorem andCode (a b : Fm) : (andF a b).code = andS a.code b.code := rfl
theorem exCode (x : Nat) (a : Fm) : (exF x a).code = exS x a.code := rfl
theorem iffCode (a b : Fm) : (iffF a b).code = iffS a.code b.code := by
  rw [iffF,andCode,impCode,impCode] <;> rfl
theorem eqCode (x y : Nat) : (Fm.eq x y).code = equal x y := rfl
theorem memCode (x y : Nat) : (Fm.mem x y).code = member x y := rfl
theorem succCode (y x : Nat) : (succ y x).code = succAt y x := rfl
theorem beforeCode (x y : Nat) (a : Fm) :
    (before x y a).code = previous x y a.code := by
  rw [before,exCode,andCode,succCode] <;> rfl

theorem seedCode : seedClaim.code = (seedFormula : Nat) := by
  rw [seedClaim,impCode,impCode,succCode,eCode,hCode] <;> rfl

theorem collapseCode : collapseClaim.code = (collapseFormula : Nat) := by
  rw [collapseClaim,impCode,beforeCode,beforeCode,hCode,eCode] <;> rfl

def Proved (a : Fm) := TheoremAt plain a.code

theorem seedProof : Proved seedClaim ↔ SeedProof := by
  unfold Proved SeedProof
  rw [seedCode]

theorem collapseProof : Proved collapseClaim ↔ CollapseProof := by
  unfold Proved CollapseProof
  rw [collapseCode]

theorem choice : Proved AC := by
  unfold Proved
  rw [choiceCode]
  exact choiceAxiom plain

theorem typed (a : Fm) : Typed plain a.code := by
  induction a with
  | eq i j => exact typedEq plain i j
  | mem i j => exact typedMem plain i j
  | neg _ h => exact h.neg
  | imp _ _ h k => exact h.imp k
  | all i _ h => exact h.all i

theorem clear {a : Fm} {v : Nat} (h : a.free v = false) : Clear plain a.code v := by
  induction a with
  | eq i j =>
    simp [Fm.free] at h
    exact clearEq plain (Ne.symm h.1) (Ne.symm h.2)
  | mem i j =>
    simp [Fm.free] at h
    exact clearMem plain (Ne.symm h.1) (Ne.symm h.2)
  | neg _ ih => exact (ih h).neg
  | imp _ _ ih jh =>
    simp [Fm.free] at h
    exact (ih h.1).imp (jh h.2)
  | all i a ih =>
    by_cases e : v = i
    · subst v
      exact bound plain i a.code
    have clean : a.free v = false := by simpa [Fm.free,e] using h
    exact (ih clean).all i

#print axioms seedProof
#print axioms collapseProof
#print axioms choice
end LTF.HUGE.Standard

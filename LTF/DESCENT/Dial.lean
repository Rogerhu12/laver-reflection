import LTF.DESCENT.Outputs

/-! The two alternating numeral programs. In particular, passing to a
successor changes the input of the primitive recursion. Its transition
discards that coordinate, so the earlier history remains usable. -/
namespace LTF.DESCENT.Dial
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES
open LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.B.Raw.ZACode (packA nextPair pairAt)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M] {n a b x y : M}

def bind (i : Nat) (a b : M) := negCode (each (num i) (arrow a (negCode b)))

theorem emit {f g : A} {p : M} (i : Nat) (h : Runs f p a) (k : Runs g p b) :
    Runs (packA i f g) p (bind i a b) :=
  runNeg (runAll runOne (runArrow h (runNeg k)))

def prog := A.iter nextPair (.lit (pairAt 0)) A.id
def State (n a b : M) := Runs prog n (pair a b)
def start (i : Nat) : M := num (B.emptyAt i).code
def up (i j : Nat) (a : M) := bind i a (num (B.succAt i j).code)

theorem initial : State (num 0 : M) (start 0) (start 1) := by
  unfold State prog A.iter
  apply (RawRec.runPrim _ _ _ _ _).mpr
  refine ⟨_,runOne,_,runRoot,?_⟩
  rw [pairAt,numCons]
  exact fun t h => h.1

theorem tick (a b : M) : Runs nextPair (pair a b) (pair (up 1 0 b) (up 0 1 a)) :=
  RawAccess.pack (emit 1 (RawAccess.tail runRoot) runOne)
    (emit 0 (RawAccess.head runRoot) runOne)

theorem next (h : State n a b) : State (S n) (up 1 0 b) (up 0 1 a) := by
  unfold State prog A.iter at *
  obtain ⟨d,hd,k,hk,rec⟩ := (RawRec.runPrim _ _ _ _ _).mp h
  rw [runLit hd,runId hk] at rec
  apply (RawRec.runPrim _ _ _ _ _).mpr
  refine ⟨_,runOne,_,runRoot,fun t ht => ?_⟩
  have tail (x i z : M) : Runs A.id.tl.tl (pair x (pair i z)) z :=
    RawAccess.tail (RawAccess.tail runRoot)
  apply ht.2 n (le_of_lt (lt_succ_self n)) (pair a b) _ _ (RawAccess.compose (tail _ _ _) (tick a b))
  apply rec t
  refine ⟨ht.1,?_⟩
  intro i hi z w hit step
  obtain ⟨v,hv,r⟩ := runComp step
  rw [RawRun.unique hv (tail n i z)] at r
  exact ht.2 _ (le_trans hi (le_of_lt (lt_succ_self n))) _ _ hit
    (RawAccess.compose (tail _ _ _) r)

theorem instanceEq {u : B.Unary} (h : State n a b)
    (c : Runs (B.Raw.instanceCode u) n y) : y = bind 0 a (num u.body.code) :=
  RawRun.unique c (emit 0 (RawAccess.head h) runOne)

end LTF.DESCENT.Dial

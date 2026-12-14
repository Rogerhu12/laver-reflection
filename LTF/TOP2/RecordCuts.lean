import LTF.Integration.Records
import LTF.TOP2.InterfaceQuotient

/-!
# The table tests as actual signed record queries

The predicate in a query is a formula of the existing relational
diagram. Membership uses its distinguished zero, and equality uses
the row operations to distinguish two raw labels. Each set-language
binder pushes one argument onto the signed environment.

The table construction uses one list of eleven fixed expressions.
A parameter assignment and the set being cut determine the query tail.
The record selection and decoding obligations remain explicit.
-/
namespace LTF.TOP2.RecordCuts
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.E.FGConsumer (Names Query)
open LTF.E.FGConsumer.Names (allAt)
open LTF.F.Signs (Raw push)
open LTF.TOP2.Quotient.Compile (slot atSlot)
variable {V R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}

/-- The designated zero and all existing variables move one place
under a binder. Only the newly bound variable reads the new slot. -/
def compile (N : Names D hp V) : B.Fm → {m : Nat} → Fin m → (Nat → Fin m) → Raw m
  | .eq i j, _, z, v => N.equalAt z (v i) (v j)
  | .mem i j, _, z, v => N.memberAt z (v i) (v j)
  | .neg p, _, z, v => .neg (compile N p z v)
  | .imp p q, _, z, v => .neg (.both (compile N p z v) (.neg (compile N q z v)))
  | .all i p, _, z, v =>
    allAt (compile N p z.succ (fun j => if j = i then 0 else (v j).succ))

variable (N : Names D hp V)

theorem correct (rows : G.Rows N.mem) (p : B.Fm) {m : Nat} (z : Fin m)
    (v : Nat → Fin m) (ρ : Fin m → V) (hz : ρ z = N.zero) :
    N.diagram.sat (compile N p z v) ρ ↔ Holds N.mem (ρ ∘ v) p := by
  induction p generalizing m with
  | eq i j => exact N.equalAt_iff rows ρ z (v i) (v j) hz
  | mem i j => exact N.memberAt_iff ρ z (v i) (v j) hz
  | neg p ih =>
    rw [compile,N.diagram.neg_rule,Holds]
    exact not_congr (ih z v ρ hz)
  | imp p q ih jh =>
    rw [compile,Holds,N.diagram.neg_rule,N.diagram.both_rule,N.diagram.neg_rule,
      ih z v ρ hz,jh z v ρ hz]
    exact ⟨fun no a => Classical.byContradiction (fun b => no ⟨a,b⟩),
      fun f h => h.2 (f h.1)⟩
  | all i p ih =>
    rw [compile,N.allAt_iff,Holds]
    apply forall_congr'
    intro x
    let w := fun j : Nat => if j = i then (0 : Fin (m+1)) else (v j).succ
    have e : push x ρ ∘ w = setAt (ρ ∘ v) i x := by
      funext j
      by_cases h : j = i
      · simp only [Function.comp_apply,w,setAt,ite_eq_left h]
        <;> rfl
      · simp only [Function.comp_apply,w,setAt,ite_eq_right h]
        <;> rfl
    exact (ih z.succ w (push x ρ) hz).trans
      (Iff.of_eq (congrArg (fun σ => Holds N.mem σ p) e))

theorem atSlots (rows : G.Rows N.mem) (p : B.Fm) {m : Nat} (z : Fin m)
    (v : Nat → Fin m) (ρ : Fin m → V) (θ : Nat → V) (hz : ρ z = N.zero)
    (values : ∀ i, i < span p → ρ (v i) = θ i) :
    N.diagram.sat (compile N p z v) ρ ↔ Holds N.mem θ p := by
  refine (correct N rows p z v ρ hz).trans (B.Fm.holds_congr p ?_)
  intro i hi
  apply values i
  apply Nat.lt_of_not_ge
  intro ge
  rw [B.ZFHelpers.above ge] at hi
  contradiction

/-- The raw map is the shift chosen by this very schedule. -/
theorem preserves (rows : G.Rows N.mem) : Quotient.Preserves N.mem N.mem N.h := by
  intro p θ
  let d := span p
  let z : Fin (d+2) := 0
  let v := fun i => (slot d i).succ
  let ρ := push N.zero (fun i : Fin (d+1) => θ i)
  have values (i : Nat) (h : i < span p) : ρ (v i) = θ i := by
    change θ (slot d i).val = θ i
    rw [atSlot (show i ≤ d from Nat.le_of_lt h)]
  exact (atSlots N rows p z v ρ θ rfl values).symm.trans
    ((F.Signs.elementary N.covers (compile N p z v) ρ).trans
      (atSlots N rows p z v (N.h ∘ ρ) (N.h ∘ θ) N.fixZero
        (fun i hi => congrArg N.h (values i hi))))

/-- The induced action is the same map used by Names.graphInLevel. -/
theorem quotientPreserves (L : G.Level N.mem) :
    Quotient.Preserves L.mem L.mem (N.shift L) := by
  let J := Quotient.makeLift L L (preserves N L.toRows)
  have e : J.map = N.shift L := by
    funext X
    obtain ⟨x,hx,rfl⟩ := L.rep X
    rfl
  rw [← e]
  exact Quotient.liftPreserves J (preserves N L.toRows)

/- The two query inputs occupy slots 0 and 1. The tail begins with
the distinguished zero in slot 2 and the set being cut in slot 3. -/
private def candidate (d : Nat) : Fin (d+5) := ⟨1,by omega⟩
private def zeroSlot (d : Nat) : Fin (d+5) := ⟨2,by omega⟩
private def boundSlot (d : Nat) : Fin (d+5) := ⟨3,by omega⟩

private def argument (d i : Nat) : Fin (d+5) :=
  if i = 0 then candidate d else (slot d i).succ.succ.succ.succ

/-- Slot zero of the separation matrix reads the second argument of
the query. All other slots are read from the parameter block. -/
def expression (p : B.Fm) : Raw (span p + 5) :=
  let d := span p
  .both (N.memberAt (zeroSlot d) (candidate d) (boundSlot d))
    (compile N p (zeroSlot d) (argument d))

def query (p : B.Fm) (θ : Nat → V) (b : V) : Query V :=
  ⟨span p + 3,expression N p,
    push N.zero (push b (fun i : Fin (span p + 1) => θ i))⟩

theorem query_iff (rows : G.Rows N.mem) (p : B.Fm) (θ : Nat → V) (b u y : V) :
    N.diagram.sat (query N p θ b).expr ((query N p θ b).args u y) ↔
      N.mem y b ∧ Holds N.mem (setAt θ 0 y) p := by
  let d := span p
  let ρ : Fin (d+5) → V := (query N p θ b).args u y
  change N.diagram.sat (.both (N.memberAt (zeroSlot d) (candidate d) (boundSlot d))
    (compile N p (zeroSlot d) (argument d))) ρ ↔ _
  rw [N.diagram.both_rule]
  refine and_congr (N.memberAt_iff ρ (zeroSlot d) (candidate d) (boundSlot d) rfl)
    (atSlots N rows p (zeroSlot d) (argument d) ρ (setAt θ 0 y) rfl ?_)
  intro i hi
  by_cases h : i = 0
  · subst i
    exact rfl
  · simp only [argument,ite_eq_right h,setAt]
    change θ (slot d i).val = θ i
    rw [atSlot (show i ≤ d from Nat.le_of_lt hi)]

/-- Each history is selected before any query input is chosen. Its
first domain contains zero, and its second domain covers the set b. -/
def Available (p : B.Fm) :=
  ∀ (θ : Nat → V) (b : V), ∃ A B C, N.Available (query N p θ b) A B C ∧
    A N.zero ∧ ∀ y, N.mem y b → B y

theorem rawSlice (rows : G.Rows N.mem) (p : B.Fm) (records : Available N p)
    (θ : Nat → V) : G.Slice N.mem (fun y => Holds N.mem (setAt θ 0 y) p) := by
  apply N.rawSlice
  intro b
  obtain ⟨A,B,C,h,zero,small⟩ := records θ b
  exact ⟨query N p θ b,A,B,C,h,zero,small,query_iff N rows p θ b⟩

theorem separation (rows : G.Rows N.mem) (p : B.Fm) (records : Available N p) :
    B.Valid N.mem (B.ZAx.sep p).form :=
  Quotient.rawValidOfSlices p (rawSlice N rows p records)

def TableRecords := ∀ p ∈ Interface.rawTableMatrices, Available N p

theorem rawTests (rows : G.Rows N.mem) (records : TableRecords N) :
    Interface.RawTableSeparation N.mem :=
  fun p hp => separation N rows p (records p hp)

/-- These same records give both the quotient level and the seven
separation tests used for the syntax and both satisfaction relations. -/
theorem level (rows : G.Rows N.mem) (records : TableRecords N) : G.Level N.mem :=
  Quotient.levelOfTests (tests := tableMatrices) rows (rawTests N rows records)

theorem support (L : G.Level N.mem) (records : TableRecords N) :
    Interface.Support L.mem :=
  Interface.supportOfTests L (rawTests N L.toRows records)

#print axioms correct
#print axioms quotientPreserves
#print axioms query_iff
#print axioms rawTests
#print axioms level
#print axioms support
end LTF.TOP2.RecordCuts

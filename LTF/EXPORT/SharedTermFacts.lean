import LTF.EXPORT.SharedVariable
import LTF.EXPORT.SharedPrimitive
import LTF.EXPORT.SharedNumeralLaws

/-! The term comparison, existence and uniqueness are constructed by
recursion on the original finite syntax. The Boolean readiness test
contains only variable names, free occurrence and alpha-index equalities.
It never tests or assumes an object-language conclusion. -/
namespace LTF.EXPORT.Shared.Terms
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)
open Contexts
open LTF.B.FromTape.Body.Witness.Index (indices sound)

abbrev N := Environment.natural

structure Facts {n : Nat} (r d : Nat) (t : Term n) (z w : Nat) where
  comparison : Both (Environment.context r d) (formalValue r d t z) (sharedValue r d t z)
  natural : Under (Environment.context r d) (formalValue r d t z) (N z)
  total : Tree (imp (Environment.context r d) (ex z (conj (N z) (formalValue r d t z))))
  unique : Under (Environment.context r d)
    (conj (formalValue r d t z) ((formalValue r d t z).change z w)) (eq w z)

def argument (r d i : Nat) := if i < d then d-1-i else r

def variableFacts {n : Nat} (r d : Nat) (i : Fin n) (z w : Nat)
    (names : Variable.Names (argument r d i.val) z w) :
    Facts r d (.var i) z w where
  comparison := Variable.comparison (Environment.context r d) (argument r d i.val) z
  natural := Variable.natural _ z w names (Environment.argument r d i.val)
  total := Variable.total _ z w names (Environment.argument r d i.val)
  unique := Variable.unique (Environment.context r d) (argument r d i.val) z w names

def numeral {n : Nat} (r d k z w : Nat) (checked : Numerals.check k z w = true) :
    Facts r d (.num k : Term n) z w where
  comparison := Numerals.compare (Environment.context r d) r d k z
  natural := Under.weaken (Numerals.natural k z (Numerals.naturalNamesOfCheck checked)) _
  total := Numerals.strongTotal (Environment.context r d) k z
    (Numerals.naturalNamesOfCheck checked)
  unique := Under.weaken (Numerals.unique k z w (Numerals.copyNamesOfCheck checked)) _

def operation {n : Nat} (k : Operations.Kind) (t u : Term n) : Term n :=
  match k with
  | .plus => .add t u
  | .times => .mul t u
  | .power => .pow t u

theorem formalOperation {n : Nat} (k : Operations.Kind) (r d : Nat) (t u : Term n) (z : Nat) :
    formalValue r d (operation k t u) z =
      Binary.node (z+1) (z+2) (formalValue r d t (z+1))
        (formalValue r d u (z+2)) (Primitive.formal k z) := by
  cases k <;> rfl

theorem sharedOperation {n : Nat} (k : Operations.Kind) (r d : Nat) (t u : Term n) (z : Nat) :
    sharedValue r d (operation k t u) z =
      Binary.node (z+1) (z+2) (sharedValue r d t (z+1))
        (sharedValue r d u (z+2)) (Primitive.raw k z) := by
  cases k <;> rfl

def copiedOperation (k : Operations.Kind) (z w : Nat) : Formula :=
  (((Primitive.formal k z).change (z+1) (w+1)).change (z+2) (w+2)).change z w

def nodeReady {n : Nat} (k : Operations.Kind) (r d : Nat) (t u : Term n) (z w : Nat) : Bool :=
  let c := Environment.context r d
  let p := formalValue r d t (z+1)
  let q := formalValue r d u (z+2)
  let g := Primitive.formal k z
  let pc := p.change (z+1) (w+1)
  let qc := q.change (z+2) (w+2)
  let gc := copiedOperation k z w
  let copied := (Binary.node (z+1) (z+2) p q g).change z w
  decide (Primitive.check k z w = true ∧
    c.occurs (z+1) = false ∧ c.occurs (z+2) = false ∧
    Binary.TotalScope.check c p q g (N (z+1)) (N (z+2)) (N z) (z+1) (z+2) z = true ∧
    Binary.UniqueScope.check c p q g pc qc gc copied (z+1) (z+2) (w+1) (w+2) z w = true ∧
    indices id copied = indices id (Binary.node (w+1) (w+2) pc qc gc) ∧
    gc.allowed (w+1) (z+1) = true ∧
    (gc.change (w+1) (z+1)).allowed (w+2) (z+2) = true ∧
    (gc.change (w+1) (z+1)).change (w+2) (z+2) = g.change z w)

def binary {n : Nat} (k : Operations.Kind) (r d : Nat) (t u : Term n) (z w : Nat)
    (left : Facts r d t (z+1) (w+1)) (right : Facts r d u (z+2) (w+2))
    (checked : nodeReady k r d t u z w = true) :
    Facts r d (operation k t u) z w := by
  let c := Environment.context r d
  let p := formalValue r d t (z+1)
  let q := formalValue r d u (z+2)
  let g := Primitive.formal k z
  let pc := p.change (z+1) (w+1)
  let qc := q.change (z+2) (w+2)
  let gc := copiedOperation k z w
  let copied := (Binary.node (z+1) (z+2) p q g).change z w
  have certificates :
      Primitive.check k z w = true ∧
      c.occurs (z+1) = false ∧ c.occurs (z+2) = false ∧
      Binary.TotalScope.check c p q g (N (z+1)) (N (z+2)) (N z) (z+1) (z+2) z = true ∧
      Binary.UniqueScope.check c p q g pc qc gc copied (z+1) (z+2) (w+1) (w+2) z w = true ∧
      indices id copied = indices id (Binary.node (w+1) (w+2) pc qc gc) ∧
      gc.allowed (w+1) (z+1) = true ∧
      (gc.change (w+1) (z+1)).allowed (w+2) (z+2) = true ∧
      (gc.change (w+1) (z+1)).change (w+2) (z+2) = g.change z w :=
    of_decide_eq_true checked
  obtain ⟨prim,cx,cy,tot,uniq,copy,moveX,moveY,moved⟩ := certificates
  have actual := Primitive.ofNames k z w (Primitive.namesOfCheck prim)
  refine ⟨?_,?_,?_,?_⟩
  · rw [formalOperation,sharedOperation]
    exact Binary.comparison (z+1) (z+2) left.comparison right.comparison
      left.natural right.natural actual.comparison cx cy
  · rw [formalOperation]
    exact Binary.natural (z+1) (z+2) actual.natural cx cy
      (Environment.naturalOutside z (z+1) (by omega))
      (Environment.naturalOutside z (z+2) (by omega))
  · rw [formalOperation]
    exact Binary.total (z+1) (z+2) z (Binary.TotalScope.ofCheck tot)
      left.total right.total actual.total
  · rw [formalOperation]
    exact Binary.unique (z+1) (z+2) (w+1) (w+2) z w
      (Binary.UniqueScope.ofCheck uniq) (sound copy) left.unique right.unique
      (Binary.moveInputs (w+1) (z+1) (w+2) (z+2) moveX moveY moved) actual.unique

/-- Every field inspected here is a finite syntactic side condition. -/
def ready {n : Nat} (r d : Nat) : Term n → Nat → Nat → Bool
  | .var i,z,w => Variable.check (argument r d i.val) z w
  | .num k,z,w => Numerals.check k z w
  | .add t u,z,w => (ready r d t (z+1) (w+1) && ready r d u (z+2) (w+2)) &&
      nodeReady .plus r d t u z w
  | .mul t u,z,w => (ready r d t (z+1) (w+1) && ready r d u (z+2) (w+2)) &&
      nodeReady .times r d t u z w
  | .pow t u,z,w => (ready r d t (z+1) (w+1) && ready r d u (z+2) (w+2)) &&
      nodeReady .power r d t u z w

/-- The returned object consists entirely of actual pure-ZF proof trees. -/
def ofReady {n : Nat} (r d : Nat) (t : Term n) (z w : Nat)
    (checked : ready r d t z w = true) : Facts r d t z w :=
  match t with
  | .var i => variableFacts r d i z w (Variable.namesOfCheck checked)
  | .num k => numeral r d k z w checked
  | .add t u => by
    obtain ⟨children,here⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp children
    exact binary .plus r d t u z w
      (ofReady r d t (z+1) (w+1) first)
      (ofReady r d u (z+2) (w+2) second) here
  | .mul t u => by
    obtain ⟨children,here⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp children
    exact binary .times r d t u z w
      (ofReady r d t (z+1) (w+1) first)
      (ofReady r d u (z+2) (w+2) second) here
  | .pow t u => by
    obtain ⟨children,here⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp children
    exact binary .power r d t u z w
      (ofReady r d t (z+1) (w+1) first)
      (ofReady r d u (z+2) (w+2) second) here
termination_by structural t

def total {n r d z w : Nat} {t : Term n} (facts : Facts r d t z w)
    (fresh : (Environment.context r d).occurs z = false) :
    Tree (imp (Environment.context r d) (ex z (formalValue r d t z))) :=
  Binary.forgetNatural z facts.total fresh

#print axioms binary
#print axioms ofReady
#print axioms total
end LTF.EXPORT.Shared.Terms

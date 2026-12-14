import LTF.B.FromTape.IterateSteps
import LTF.B.FromTape.WitnessAlpha
import LTF.B.FromTape.WitnessLevel

/-! Read the unmodified addZ term and attach the derived universal
step inside its three existential binders. Its domain, graph and
empty index stay available for the remaining recursion clauses. -/
namespace LTF.B.FromTape.Iterate
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (T Z N eqZ emptyZ functionOn atZ succZ onSet ex₃ exZ)
open Body.Reify (Builder)

local infixr:40 " ∧ᵢ " => LaverReflection.joinZ LaverReflection.andS

def addTail (y f : T) : Z :=
  onSet y fun i => ex₃ fun j u v =>
    succZ i j ∧ᵢ atZ f i u ∧ᵢ atZ f j v ∧ᵢ succZ u v

def addBody (x y z d f o : T) : Z :=
  succZ y d ∧ᵢ functionOn f d ∧ᵢ emptyZ o ∧ᵢ
    (exZ fun b => eqZ x b ∧ᵢ atZ f o b) ∧ᵢ atZ f y z ∧ᵢ addTail y f

universe u

private def makeTail (kit : Builder.{u}) {y f : T} (Y : kit.name y) (F : kit.name f) :
    kit.out (addTail y f) :=
  kit.onS Y fun _ I => kit.e3 fun _ J _ U _ V =>
    kit.conj (kit.succ I J) (kit.conj (kit.entry F I U)
      (kit.conj (kit.entry F J V) (kit.succ U V)))

private def makeBody (kit : Builder.{u}) {x y z d f o : T}
    (X : kit.name x) (Y : kit.name y) (Zz : kit.name z)
    (D : kit.name d) (F : kit.name f) (O : kit.name o) :
    kit.out (addBody x y z d f o) :=
  kit.conj (kit.succ Y D) (kit.conj (kit.func F D)
    (kit.conj (kit.univ fun _ I => kit.neg (kit.mem I O))
      (kit.conj (kit.exist fun _ B => kit.conj (kit.eqn X B) (kit.entry F O B))
        (kit.conj (kit.entry F Y Zz) (makeTail kit Y F)))))

private def makeAdd (kit : Builder.{u}) {x y z : T}
    (X : kit.name x) (Y : kit.name y) (Zz : kit.name z) :
    kit.out (LaverReflection.addZ x y z) :=
  kit.e3 fun _ D _ F _ O => makeBody kit X Y Zz D F O

open Body.Reify (Exact syntaxKit)
open Body.Witness (Arrow underEx moveIn functionAt)
open Body.Witness.Index (sound)

private def term : Exact (LaverReflection.addZ (N 31) (N 0) (N 32)) :=
  makeAdd syntaxKit (x := N 31) (y := N 0) (z := N 32) () () ()

private def inside : Exact (addBody (N 31) (N 0) (N 32) (N 1) (N 2) (N 3)) :=
  makeBody syntaxKit (x := N 31) (y := N 0) (z := N 32) (d := N 1)
    (f := N 2) (o := N 3) () () () () () ()

private def part : Exact (addTail (N 0) (N 2)) :=
  makeTail syntaxKit (y := N 0) (f := N 2) () ()

def rawAdd : Fm := (term (N 1)).val
def rawBody : Fm := (inside (N 4)).val
def rawStep : Fm := (part (N 4)).val

theorem rawAdd_code : rawAdd.code =
    Body.read (LaverReflection.addZ (N 31) (N 0) (N 32) (N 1) 0) :=
  (term (N 1)).property

theorem rawStep_code : rawStep.code =
    Body.read (addTail (N 0) (N 2) (N 4) 0) := (part (N 4)).property

private def existsFm (i : Nat) (p : Fm) : Fm := .neg (.all i (.neg p))

private theorem fromExists (i : Nat) (p : Fm) :
    fromB (existsFm i p) = ex i (fromB p) := rfl

private theorem rawAdd_formula :
    rawAdd = existsFm 1 (existsFm 2 (existsFm 3 rawBody)) := rfl

theorem rawAdd_shape : fromB rawAdd = ex 1 (ex 2 (ex 3 (fromB rawBody))) := by
  rw [rawAdd_formula,fromExists,fromExists,fromExists]

private def chain {p q r : Formula} (a : Arrow p q) (b : Arrow q r) : Arrow p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

def matchStep : Arrow (fromB rawStep) (samples addition) := sound rfl

private def matchFunctionNames :
    Arrow (Body.Witness.newFunction 4 2 1) (Body.Witness.newFunction 9 2 1) :=
  sound rfl

private def functionValues : Arrow (Body.Witness.newFunction 9 2 1) values := by
  rw [← Body.Witness.independentFunction 9 2 1]
  exact chain (Body.Witness.functionBack (2 : Fin 9) 1) fromFunction

private def matchFunction : Arrow (fromB (functionAt 4 2 1)) values := by
  rw [Body.Witness.independentFunction]
  exact chain matchFunctionNames functionValues

private def matchSucc : Arrow (Body.Witness.successor 0 1 4) (Formula.succAt 0 1) := sound rfl

def enhance : Arrow (conj Natural.original (fromB rawBody))
    (conj (fromB rawBody) addSteps) := by
  let data := conj Natural.original (fromB rawBody)
  have h : Seq [data] data := Seq.top
  have n : Seq [data] (nat 0) := (Seq.mp.liftTree Natural.towardsFormal).mp h.first
  have s := (Seq.mp.liftTree matchSucc).mp h.second.first
  have v := (Seq.mp.liftTree matchFunction).mp h.second.second.first
  have a : Seq [data] frame := n.pair (s.pair v)
  have u : Seq [data] (fromB rawStep) := h.second.second.second.second.second.second
  have k := (Seq.mp.liftTree matchStep).mp u
  exact (h.second.pair (((Seq.mp.liftTree convertAdd).mp a).mp k)).intro.proof

private def liftAt {p q : Formula} (i : Nat) (fr : Natural.original.occurs i = false)
    (d : Arrow (conj Natural.original p) q) :
    Arrow (conj Natural.original (ex i p)) (ex i q) :=
  chain (moveIn i _ _ fr) (underEx i d)

def enriched := ex 1 (ex 2 (ex 3 (conj (fromB rawBody) addSteps)))

def enrich : Arrow (conj Natural.original (fromB rawAdd)) enriched := by
  rw [rawAdd_shape]
  exact liftAt 1 (by decide) (liftAt 2 (by decide) (liftAt 3 (by decide) enhance))

open LTF.A.Model

theorem enrich_PA {M : Type} [Ops M] [IsPA M] :
    Implies (num (toB (conj Natural.original (fromB rawAdd))).code : M)
      (num (toB enriched).code) :=
  Natural.fromTree enrich

#check rawAdd_code
#check enrich
#check enrich_PA
#print axioms rawAdd_code
#print axioms enrich
#print axioms enrich_PA

end LTF.B.FromTape.Iterate

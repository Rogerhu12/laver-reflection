import LTF.B.FromTape.IterateAdd
import LTF.B.FromTape.IterateTotal

/-! Fixed pure ZF implication between the actual addition graphs.
The input has x at 31, y at 0 and the result at 32. These names
are free on both sides. No witness to the recursive graph is
supplied as a hypothesis of the final theorem. -/
namespace LTF.B.FromTape.Iterate.Plus
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (T N)
open Body.Witness (Arrow functionAt)
open Body.Witness.Index (sound)

private def natTerm (i : Nat) : Body.Reify.Exact (LaverReflection.natZ (N i)) :=
  Body.Reify.syntaxKit.natural (a := N i) ()

def xArg := fromB (natTerm 31 (N 1)).val
def guard := conj xArg Natural.original
def source := conj xArg (conj Natural.original (fromB rawAdd))

private theorem argCode (i : Nat) :
    (toB (fromB (natTerm i (N 1)).val)).code =
      Body.read (LaverReflection.natZ (N i) (N 1) 0) := by
  rw [roundtrip]
  exact (natTerm i (N 1)).property

private theorem conjCode {p q : Formula} {a b : T}
    (u : (toB p).code = Body.read (a 0)) (v : (toB q).code = Body.read (b 0)) :
    (toB (conj p q)).code = Body.read (LaverReflection.andS a b 0) := by
  change B.node 2 [B.node 3 [(toB p).code,B.node 2 [(toB q).code]]] = _
  rw [u,v] <;> rfl

def sourceCode := Body.read (LaverReflection.andS
  (LaverReflection.natZ (N 31) (N 1))
  (LaverReflection.andS (LaverReflection.natZ (N 0) (N 1))
    (LaverReflection.addZ (N 31) (N 0) (N 32) (N 1))) 0)

theorem source_code : (toB source).code = sourceCode := by
  have y : (toB Natural.original).code = Body.read (LaverReflection.natZ (N 0) (N 1) 0) :=
    argCode 0
  have u : (toB (fromB rawAdd)).code =
      Body.read (LaverReflection.addZ (N 31) (N 0) (N 32) (N 1) 0) := by
    rw [roundtrip]
    exact rawAdd_code
  exact conjCode (a := LaverReflection.natZ (N 31) (N 1))
    (b := LaverReflection.andS (LaverReflection.natZ (N 0) (N 1))
      (LaverReflection.addZ (N 31) (N 0) (N 32) (N 1))) (argCode 31)
      (conjCode (a := LaverReflection.natZ (N 0) (N 1))
        (b := LaverReflection.addZ (N 31) (N 0) (N 32) (N 1)) y u)

private def firstGuard : Arrow xArg (nat 31) :=
  specialize 0 31 Natural.towardsFormal (by decide)

private def successor : Arrow (Body.Witness.successor 0 1 4) (Formula.succAt 0 1) := sound rfl

private def compose {p q r : Formula} (a : Arrow p q) (b : Arrow q r) : Arrow p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

/-- Compare the named syntax before applying the large reifier equality. -/
private def names9 :
    Arrow (Body.Witness.newFunction 4 2 1) (Body.Witness.newFunction 9 2 1) :=
  sound rfl

private def values9 : Arrow (Body.Witness.newFunction 9 2 1) values := by
  rw [← Body.Witness.independentFunction 9 2 1]
  exact compose (Body.Witness.functionBack (2 : Fin 9) 1) fromFunction

def getFunction : Arrow (fromB (functionAt 4 2 1)) values := by
  rw [Body.Witness.independentFunction]
  exact compose names9 values9

private def names8 :
    Arrow (Body.Witness.newFunction 4 2 1) (Body.Witness.newFunction 8 2 1) :=
  sound rfl

private def pairProjection : Arrow (Body.Witness.oldFunction 8 2 1) Assemble.oldPairs := by
  have h : Seq [Body.Witness.oldFunction 8 2 1] (Body.Witness.oldFunction 8 2 1) := Seq.top
  exact h.first.intro.proof

private def pairs8 : Arrow (Body.Witness.newFunction 8 2 1) Assemble.oldPairs :=
  compose (Body.Witness.functionFrom 8 2 1 (by decide)) pairProjection

def getPairs : Arrow (fromB (functionAt 4 2 1)) Assemble.oldPairs := by
  rw [Body.Witness.independentFunction]
  exact compose names8 pairs8

private def zero : Arrow (all 4 (neg (mem 4 3))) (vacuous 3) := sound rfl

private def first : Arrow (ex 4 (conj (eq 31 4) (entryAt 5 3 4))) (ex 21 (Range.first 21)) :=
  sound rfl

private def endpoint : Arrow (entryAt 4 0 32) Assemble.finalValue := sound rfl

def opened : Arrow (conj guard (fromB rawBody)) Assemble.implementation := by
  let Δ := [conj guard (fromB rawBody)]
  have h : Seq Δ (conj guard (fromB rawBody)) := Seq.top
  have r := h.second
  have x := (Seq.mp.liftTree firstGuard).mp h.first.first
  have y : Seq Δ (nat 0) := (Seq.mp.liftTree Natural.towardsFormal).mp h.first.second
  have d := (Seq.mp.liftTree successor).mp r.first
  have v := (Seq.mp.liftTree getFunction).mp r.second.first
  have c := (Seq.mp.liftTree getPairs).mp r.second.first
  have z := (Seq.mp.liftTree zero).mp r.second.second.first
  have a := (Seq.mp.liftTree first).mp r.second.second.second.first
  have b := (Seq.mp.liftTree endpoint).mp r.second.second.second.second.first
  have k := ((Seq.mp.liftTree enhance).mp (h.first.second.pair r)).second
  have f : Seq Δ frame := y.pair (d.pair v)
  have i : Seq Δ Range.start := x.pair (z.pair a)
  have e : Seq Δ Assemble.evidence := f.pair (c.pair (i.pair (k.pair b)))
  exact ((Seq.mp.liftTree Assemble.add).mp e).intro.proof

private def forget {p : Formula} (i : Nat) (u : guard.occurs i = false)
    (v : Assemble.implementation.occurs i = false)
    (d : Arrow (conj guard p) Assemble.implementation) :
    Arrow (conj guard (ex i p)) Assemble.implementation := by
  have h : Seq [conj guard (ex i p)] (conj guard (ex i p)) := Seq.top
  have r := (Seq.mp.liftTree d).mp (h.first.weak.pair Seq.top)
  exact (Seq.obtainEx h.second r (by simp [Fresh,conj,ex,occurs,u]) v).intro.proof

private theorem oneFree : Assemble.implementation.occurs 1 = false := by decide
private theorem twoFree : Assemble.implementation.occurs 2 = false := by decide
private theorem threeFree : Assemble.implementation.occurs 3 = false := by decide

def convert : Arrow source Assemble.implementation := by
  have a := forget 3 (by decide) threeFree opened
  have b := forget 2 (by decide) twoFree a
  have c := forget 1 (by decide) oneFree b
  have h : Seq [source] source := Seq.top
  have t := h.second.second
  rw [rawAdd_shape] at t
  exact ((Seq.mp.liftTree c).mp ((h.first.pair h.second.first).pair t)).intro.proof

def tape : B.Tape := (compile convert).val

theorem tapeCheck : B.check .zf tape
    (.imp (toB source) (B.ArithGraph.addition (31 : Fin 33) 0 32).body) = true := by
  have h : B.check .zf (compile convert).val
      (.imp (toB source) (toB Assemble.implementation)) = true := (compile convert).property
  simpa only [tape,Assemble.implementation,roundtrip] using h

open LTF.A.Model

theorem convert_PA {M : Type} [Ops M] [IsPA M] :
    Implies (num sourceCode : M) (num (B.ArithGraph.addition (31 : Fin 33) 0 32).body.code) := by
  have h := Natural.fromTree (M := M) convert
  rw [source_code,Assemble.implementation,roundtrip] at h
  exact h

#check source_code
#check convert
#check tapeCheck
#check convert_PA
#print axioms source_code
#print axioms convert
#print axioms tapeCheck
#print axioms convert_PA

end LTF.B.FromTape.Iterate.Plus

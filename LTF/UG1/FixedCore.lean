import LTF.UG1.LimitLanguage

/-! Fixed formulas use external names 100 through 125. A corresponding
internal variable name is stored in a separate slot 70 through 95. -/
namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def Rel : Formula → Nat → Formula
  | .mem i j, _ => mem i j
  | .eq i j, _ => eq i j
  | .neg p, v => neg (Rel p v)
  | .imp p q, v => imp (Rel p v) (Rel q v)
  | .all i p, v => all i (imp (mem i v) (Rel p v))

def context := conj (Endpoint.trans 3) (conj (Endpoint.trans 4) OpenB.elementary)
def target (p : Formula) := imp context (imp Coordinate.graphs
  (iff (((Rel p 3).change 100 31).change 101 32) (((Rel p 4).change 100 41).change 101 42)))

def idx (i : Nat) := i - 30
def forms : List Formula → Formula
  | [] => eq 60 60
  | p :: ps => conj p (forms ps)

def allVars : List Nat → Formula → Formula
  | [], p => p
  | x::xs, p => all x (allVars xs p)

def clear (xs : List Nat) (Γ : List Formula) :=
  xs.all fun i => Γ.all fun p => !p.occurs i

variable {Γ : List Formula} {p q : Formula} {xs : List Nat}

def close (d : Seq Γ p) : (vs : List Nat) → clear vs Γ = true → Seq Γ (allVars vs p)
  | [], _ => d
  | i::rest, h => Seq.gen i (close d rest (Bool.and_eq_true_iff.mp h).2)
      (fresh (Bool.and_eq_true_iff.mp h).1)

def expose : (vs : List Nat) → Seq Γ (allVars vs p) → Seq Γ p
  | [], d => d
  | _::rest, d => expose rest d.spec

def choose (p : Formula) : (ps : List Formula) → Seq Γ (forms ps) → p ∈ ps → Seq Γ p
  | [], _, h => False.elim (by simpa using h)
  | a::rest, d, h => if e : p = a then e.symm ▸ d.first else
    choose p rest d.second ((List.mem_cons.mp h).resolve_left e)

def listProof : (ps : List Formula) → (∀ p, p ∈ ps → Seq Γ p) → Seq Γ (forms ps)
  | [], _ => Seq.ax (.refl 60)
  | p::ps, h => Seq.pair (h p List.mem_cons_self)
      (listProof ps fun r m => h r (List.mem_cons_of_mem _ m))

def ords : Nat → List Nat
  | 0 => []
  | n + 1 => (70+n) :: ords n
def names := ords 26
def apart (ns : List Nat) (i : Nat) :=
  forms ((ns.filter fun j => i != j).map fun j => neg (eq i j))
def facts (ns : List Nat) (d : Nat) :=
  conj (forms (ns.map (fun i => mem i d))) (forms (ns.map (apart ns)))
def support := facts names 6

def coordinates (xs : List Nat) (s : Nat) :=
  forms (xs.map (fun i => query s (idx i) i))
def row (xs : List Nat) (v s : Nat) := conj (maps s 6 v) (coordinates xs s)

def eqAtom (i j : Nat) : Limit.Op := fun _ _ s => ex 45 (ex 46
  (conj (query s i 45) (conj (query s j 46) (eq 45 46))))
def makeE := all 51 (all 52 (imp (conj (mem 51 6) (mem 52 6))
  (ex 53 (node 53 (eqAtom 51 52)))))
def fixed := conj support (conj makeE Limit.constructors)

def meaning (xs : List Nat) (p : Formula) (v t c s : Nat) :=
  allVars xs (imp (row xs v s) (iff (query t c s) (Rel p v)))
def coded (xs : List Nat) (p : Formula) (c : Nat) :=
  conj (mem c 7) (conj (all 10 (meaning xs p 3 8 c 10)) (all 10 (meaning xs p 4 9 c 10)))
abbrev Code (xs : List Nat) (p : Formula) := Rule fixed (ex 53 (coded xs p 53))

def toName (xs : List Nat) (p : Formula) (k : Nat) :=
  let a := coded xs p k
  a.allowed k 53 && decide (a.change k 53 = coded xs p 53) &&
    !(ex k a).occurs 53
def named (d : Code xs p) (k : Nat) (ok : toName xs p k = true) :
    Rule fixed (ex k (coded xs p k)) := by
  simp only [toName,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  have a : Seq [fixed] (ex 53 (coded xs p 53)) := ⟨d⟩
  have b : Seq [fixed] (ex k (coded xs p k)) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) ok.2
    apply witnessAt 53 _ ok.1.1
    rw [ok.1.2]
    exact Seq.top
  exact b.intro.proof

end LTF.UG1.Fixed

import LTF.C.Minimum

/-!
# Graphs and restrictions in Hilbert syntax

The ambient set D has name 10. The graph or relation G and its restriction
H use the fresh names computed by separation. The pair object has name 0,
its coordinates have names 1 and 2. No pair existence or uniqueness
assumption is needed to prove agreement on all eligible queries.
-/
namespace LTF.C.Hilbert.Restriction
open Formula

/-- A two-element set, allowing coincident elements. -/
def unordered (v x y t : Nat) : Formula :=
  all t (iff (mem t v) (imp (neg (eq t x)) (eq t y)))

/-- Pure formula saying that variable 0 is the Kuratowski pair of 1 and 2.
The temporary objects 3 and 4 represent {1} and {1,2}. -/
def ordered : Formula :=
  ex 3 (conj (singleton 3 1 5)
    (ex 4 (conj (unordered 4 1 2 6) (unordered 0 3 4 7))))

/-- false restricts only the source. true restricts both coordinates. -/
def target (both : Bool) := if both then conj (mem 2 10) ordered else ordered

def matrix (both : Bool) := ex 1 (conj (mem 1 10) (ex 2 (target both)))

def guard (both : Bool) :=
  if both then conj (mem 1 10) (mem 2 10) else mem 1 10

/-- Bare comprehension, with the exact separation template. -/
def graph : Tree (matrix false).separate := .leaf (.separation _)
def trace : Tree (matrix true).separate := .leaf (.separation _)

/-- Query G at any pair satisfying the indicated test. -/
def query (test : Formula) (g : Nat) := ex 0 (conj test (mem 0 g))

def agreement (both : Bool) (test : Formula) :=
  let p := matrix both
  all 1 (all 2 (imp (guard both)
    (iff (query test p.subset) (query test p.domain))))

/-- A single witness H satisfies both the defining biconditional and
agreement on the indicated queries. -/
def sentence (both : Bool) (test : Formula) :=
  let p := matrix both
  closed (all p.domain (ex p.subset (conj p.defining (agreement both test))))

variable {Γ : List Formula} {b : Bool} {r : Formula}

def eligible (h : Seq Γ (guard b)) (k : Seq Γ ordered) : Seq Γ (matrix b) := by
  apply Seq.witness 1
  cases b with
  | false => exact Seq.pair h (Seq.witness 2 k)
  | true => exact Seq.pair h.first (Seq.witness 2 (Seq.pair h.second k))

/-- For one pair, either membership assertion lets us derive the other. -/
def membership (d : Seq Γ (matrix b).defining)
    (h : Seq Γ (guard b)) (k : Seq Γ ordered) :
    Seq Γ (iff (mem 0 (matrix b).subset) (mem 0 (matrix b).domain)) := by
  apply Seq.pair
  · exact Seq.intro (d.spec.first.weak.mp Seq.top).first
  · exact Seq.intro (d.spec.second.weak.mp (Seq.pair Seq.top (eligible h k).weak))

/-- Transfer a predicate of the pair in either direction through the
membership biconditional, keeping the *same* existential witness. -/
def liftQuery {v w : Nat} (fr : Fresh 0 Γ)
    (s : Seq (conj r (mem 0 v)::Γ) (imp (mem 0 v) (mem 0 w))) :
    Seq Γ (imp (query r v) (query r w)) := by
  let t := conj r (mem 0 v)
  have h : Seq (t::Γ) (query r w) :=
    Seq.witness 0 (Seq.pair Seq.top.first (s.mp Seq.top.second))
  apply Seq.intro
  apply Seq.obtainEx Seq.top
  · exact h.intro.weak.weak.mp Seq.top
  · exact fr.cons (by simp [ex,occurs])
  · simp [query,ex,occurs]

def inside (b : Bool) (r : Formula) (implies : Tree (imp r ordered)) :
    Seq [(matrix b).defining] (agreement b r) := by
  let p := matrix b
  let Δ := [guard b,p.defining]
  have f (i : Nat) (lt : i < 3) : Fresh i [p.defining] := by
    match i with
    | 0 | 1 | 2 => cases b <;> simp only [Fresh,List.mem_singleton,forall_eq] <;> decide
    | _+3 => omega
  have fr : Fresh 0 Δ := (f 0 (by decide)).cons (by cases b <;> decide)
  have aux (v : Nat) : Seq (conj r (mem 0 v)::Δ)
      (iff (mem 0 p.subset) (mem 0 p.domain)) := by
    have e : Seq (conj r (mem 0 v)::Δ) ordered :=
      (Seq.mp.liftTree implies).mp Seq.top.first
    exact membership Seq.top.weak.weak Seq.top.weak e
  apply Seq.gen 1 _ (f 1 (by decide))
  apply Seq.gen 2 _ (f 2 (by decide))
  apply Seq.intro
  exact Seq.pair (liftQuery fr (aux p.subset).first) (liftQuery fr (aux p.domain).second)

/-- Discharge the local defining equivalence by separation. -/
def restriction (b : Bool) (r : Formula) (implies : Tree (imp r ordered)) :
    Tree (sentence b r) := by
  let p := matrix b
  let output := ex p.subset (conj p.defining (agreement b r))
  have localProof : Seq [p.defining] output :=
    Seq.witness p.subset (Seq.pair Seq.top (inside b r implies))
  have globalProof : Seq [] output := Seq.obtainEx (separationAt p) localProof
    (by simp [Fresh]) (by simp [output,ex,occurs])
  exact Tree.bindAll (Tree.generalize p.domain globalProof.proof)

def graphAgreement : Tree (sentence false ordered) :=
  restriction false ordered (Seq.self (Γ:=[]) ordered).proof

def traceAgreement : Tree (sentence true ordered) :=
  restriction true ordered (Seq.self (Γ:=[]) ordered).proof

/-- The extra test may mention the pair, both coordinates and parameters.
Names for the source and the restricted graph, when present, have the
binding specified by sentence. -/
def assertion (both : Bool) (a : Formula) : Tree (sentence both (conj ordered a)) :=
  restriction both _ (Seq.intro (Seq.top (Γ:=[]) (p:=conj ordered a)).first).proof

end LTF.C.Hilbert.Restriction

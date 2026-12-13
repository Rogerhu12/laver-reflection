import LTF.C.TraceProduct

/-!
# The carrier of traces

The bound for separation is the actual power set of D. The carrier uses
every clean trace of a member of the pool. No representative is selected
globally. The proof of closure for a given interpolation uses the very same
K that describes the product trace.
-/
namespace LTF.C.Hilbert.TraceCarrier
open Formula
open Height (D F K T clean describes keep pool traceData)
open TraceProduct (domainFacts prodAt)
open Stage (carrier elt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def witness (x g : Nat) := conj (mem g pool) (describes D x g)
def represented (x : Nat) := ex F (witness x F)
def eligible (x : Nat) := conj (clean x) (represented x)
def law := all 3 (iff (elt 3) (eligible 3))

-- In the separation matrix, 0 names the candidate trace. Use 13 for
-- its members until after instantiating the defining equivalence.
private def raw (x : Nat) := all 13 (imp (mem 13 x) (keep 13))
private def mask := conj (raw 0) (represented 0)
private def sub := all 13 (imp (mem 13 47) (mem 13 D))
private def power := all 47 (iff (mem 47 41) sub)
private def ctx := [mask.defining,power,domainFacts]

private def select : Seq ctx (iff (mem 47 42) (eligible 47)) := by
  have h : Seq ctx mask.defining := Seq.top
  have p : Seq ctx power := Seq.top.weak
  have d : Seq ctx domainFacts := Seq.top.weak.weak
  have e : Seq ctx (iff (mem 47 42)
      (conj (mem 47 41) (conj (raw 47) (represented 47)))) :=
    h.inst 47 (by decide +kernel)
  have a := Alpha.sound 1 (raw 47) (clean 47) (by decide)
  have b := Alpha.sound 1 (clean 47) (raw 47) (by decide)
  apply Seq.pair
  · apply Seq.intro
    have r := (e.first.weak.mp Seq.top).second
    exact Seq.pair ((Seq.mp.liftTree a).mp r.first) r.second
  · apply Seq.intro
    have r : Seq (eligible 47::ctx) (eligible 47) := Seq.top
    have u := ((Seq.mp.liftTree TraceProduct.subset).mp d.weak).mp r.first
    have v := p.spec.second.weak.mp u
    exact e.second.weak.mp (Seq.pair v
      (Seq.pair ((Seq.mp.liftTree b).mp r.first) r.second))

private def enter : Seq ctx (ex carrier law) := by
  have g := Seq.gen 47 select (fresh (by decide +kernel))
  have r : Seq ctx (iff (mem 3 42) (eligible 3)) := g.inst 3 (by decide +kernel)
  have t := Seq.gen 3 r (fresh (by decide +kernel))
  let n := all carrier (neg law)
  have h : Seq (n::ctx) n := Seq.top
  exact Seq.deny t.weak (h.inst 42 (by decide +kernel))

def derive : Tree (imp domainFacts (ex carrier law)) := by
  have p : Seq [domainFacts] (ex 41 power) :=
    Alpha.convert ((Seq.ax .power).inst D (by decide)) (by decide)
  have h : Seq [domainFacts] (ex carrier law) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx (separationAt mask) enter (fresh (by decide)) (by decide)
  exact h.intro.proof

def inputMember : Tree (imp law (imp traceData (elt 3))) := by
  have h : Seq [traceData,law] traceData := Seq.top
  have l : Seq [traceData,law] law := Seq.top.weak
  have r := Seq.witness F (Seq.pair h.first.first h.first.second.second)
  exact (l.spec.second.mp (Seq.pair h.first.second.first r)).intro.intro.proof

def outputMember : Tree (imp law (imp (mem K pool)
    (imp (conj (clean T) (describes D T K)) (elt T)))) := by
  let Γ := [conj (clean T) (describes D T K),mem K pool,law]
  have h : Seq Γ (conj (clean T) (describes D T K)) := Seq.top
  have k : Seq Γ (mem K pool) := Seq.top.weak
  have l : Seq Γ law := Seq.top.weak.weak
  have v : Seq Γ (iff (elt T) (eligible T)) := l.inst T (by decide +kernel)
  have r : Seq Γ (represented T) := by
    let n := all F (neg (witness T F))
    have a : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair k h.second).weak (a.inst K (by decide))
  exact (v.second.mp (Seq.pair h.first r)).intro.intro.intro.proof

def uniqueOutput := all 48 (imp (prodAt 48) (eq T 48))
def productMember := ex T (conj (elt T) (conj (prodAt T)
  (conj (describes D T K) uniqueOutput)))
def preserves := all 48 (imp (prodAt 48) (elt 48))

private def transfer : Tree (imp law (imp traceData
    (imp TraceProduct.result (conj productMember preserves)))) := by
  let Γ := [TraceProduct.result,traceData,law]
  have h : Seq Γ traceData := Seq.top.weak
  have l : Seq Γ law := Seq.top.weak.weak
  have z := ((Seq.mp.liftTree outputMember).mp l).mp h.second.first
  have w : Seq Γ (conj productMember preserves) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let a := conj (prodAt T) (conj (describes D T K) uniqueOutput)
    have b : Seq (a::Γ) a := Seq.top
    have m := z.weak.mp (Seq.pair b.first.first b.second.first)
    have c : Seq (a::Γ) preserves := by
      apply Seq.gen 48 _ (fresh (by decide +kernel))
      apply Seq.intro
      have e := b.second.second.spec.weak.mp Seq.top
      exact eqMove e m.weak (by decide)
    exact Seq.pair (Seq.witness T (Seq.pair m b)) c
  exact w.intro.intro.intro.proof

def conclusion := conj (elt 3) (conj productMember preserves)

def closure : Tree (imp domainFacts (imp law (imp traceData conclusion))) := by
  let Γ := [traceData,law,domainFacts]
  have h : Seq Γ traceData := Seq.top
  have l : Seq Γ law := Seq.top.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree inputMember).mp l).mp h
  have b := ((Seq.mp.liftTree TraceProduct.construct).mp d).mp h
  have c := (((Seq.mp.liftTree transfer).mp l).mp h).mp b
  exact (Seq.pair a c).intro.intro.intro.proof

def carrierTape : Checked (imp domainFacts (ex carrier law)) := compile derive
def closureTape : Checked (imp domainFacts (imp law (imp traceData conclusion))) :=
  compile closure

#check carrierTape
#print axioms carrierTape
#check closureTape
#print axioms closureTape

end LTF.C.Hilbert.TraceCarrier

import LTF.C.BoundedGraph
import LTF.C.Height

/-!
The two coordinates of an edge are a point and a set of ordered
pairs.  The set is the restriction of the right trace to the square
of a hierarchy value strictly below gamma.  The only set used as
a bound for separating the whole relation is D itself.
-/
namespace LTF.C.Hilbert.SegmentGraph
open Formula
open Height (D gamma segments pairAt inSquare)
open Descent (edge)
open EntryCanon (query)
open Ordered (op)

def right := 49
def keep (v w : Nat) := ex 15 (ex 16 (conj (inSquare v) (pairAt w)))
def segment (v s : Nat) := all 0 (iff (mem 0 s) (conj (mem 0 right) (keep v 0)))
def below := conj (mem 24 gamma) (query RankRule.H 24 25)
def atLevel (x s : Nat) := conj below (conj (mem x 25) (segment 25 s))
def eligible (x s : Nat) :=
  conj (conj (mem x D) (mem s D)) (ex 24 (ex 25 (atLevel x s)))
def law (g : Nat) := all 15 (all 17 (iff (edge g 15 17) (eligible 15 17)))
def bounded (g : Nat) := all 15 (all 17 (imp (edge g 15 17) (mem 17 D)))
def result := ex segments (conj (law segments) (bounded segments))

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def entry (w x s : Nat) := conj (op w x s) (eligible x s)
private def selectAt (w : Nat) := ex 37 (ex 38 (entry w 37 38))
private def mask := selectAt 0
private def definition :=
  all 0 (iff (mem 0 53) (conj (mem 0 D) mask))
private def ctx := [definition,LevelQuery.cells D]

/-- Separate in D, even if the right trace itself is outside D. -/
private def separate : Tree (ex 53 definition) := by
  let p := all mask.domain (ex mask.subset mask.defining)
  have d : Seq [] p := ⟨Tree.omitBind p p.bound (.leaf (.separation mask))⟩
  have a : Seq [] (ex 53 definition) := d.inst D (by decide +kernel)
  exact a.proof

private def introPair : Tree (imp (entry 16 47 48) (selectAt 16)) := by
  have h : Seq [entry 16 37 38] (entry 16 37 38) := Seq.top
  let t := Tree.generalize 37 (Tree.generalize 38
    (Seq.witness 37 (Seq.witness 38 h)).intro.proof)
  have a : Seq [] (imp (entry 16 47 48) (selectAt 16)) :=
    ((Seq.mp.liftTree t).inst 47 (by decide +kernel)).inst 48 (by decide +kernel)
  exact a.proof

private def coords : Tree (imp (op 16 37 38) (imp (op 16 47 48)
    (conj (eq 37 47) (eq 38 48)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have z : Seq [] (imp (op 16 37 38) (imp (op 16 47 48)
      (conj (eq 37 47) (eq 38 48)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst
      38 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  exact z.proof

private def entryTest : Seq ctx (iff (mem 16 53) (conj (mem 16 D) (selectAt 16))) :=
  (Seq.top : Seq ctx definition).inst 16 (by decide +kernel)

private def read : Seq (query 53 47 48::ctx) (eligible 47 48) := by
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
  let a := conj (mem 16 53) (op 16 47 48)
  let Γ := a::query 53 47 48::ctx
  have h : Seq Γ a := Seq.top
  apply Seq.obtainEx (entryTest.first.weak.weak.mp h.first).second _
    (fr (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
  let v := entry 16 37 38
  have b : Seq (v::ex 38 v::Γ) v := Seq.top
  have e := ((Seq.mp.liftTree coords).mp b.first).mp h.second.weak.weak
  have t : Seq (v::ex 38 v::Γ) (eligible 47 38) :=
    eqMove e.first b.second (by decide +kernel)
  exact eqMove e.second t (by decide +kernel)

private def write : Seq (eligible 47 48::ctx) (query 53 47 48) := by
  let Γ := eligible 47 48::ctx
  have h : Seq Γ (eligible 47 48) := Seq.top
  have a : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak
  have t : Seq Γ (query D 47 48) :=
    ((a.inst 47 (by decide)).inst 48 (by decide)).mp h.first
  apply Seq.obtainEx t _ (fr (by decide +kernel)) (by decide)
  let p := conj (mem 16 D) (op 16 47 48)
  have z : Seq (p::Γ) p := Seq.top
  have w := (Seq.mp.liftTree introPair).mp (Seq.pair z.second h.weak)
  exact Seq.witness 16 (Seq.pair
    (entryTest.second.weak.weak.mp (Seq.pair z.first w)) z.second)

/-- Convert to the edge representation before using names 15 and 17. -/
private def laws : Seq ctx (law 53) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have a : Seq ctx (iff (query 53 47 48) (edge 53 47 48)) :=
    (((Seq.mp.liftTree u).inst 53 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  have b : Seq ctx (iff (edge 53 47 48) (eligible 47 48)) := Seq.pair
    (Seq.intro (read.intro.weak.mp (a.second.weak.mp Seq.top)))
    (Seq.intro (a.first.weak.mp write))
  have c := Seq.gen 47 (Seq.gen 48 b (fr (by decide +kernel))) (fr (by decide +kernel))
  have r : Seq ctx (iff (edge 53 15 17) (eligible 15 17)) :=
    (c.inst 15 (by decide +kernel)).inst 17 (by decide +kernel)
  exact Seq.gen 15 (Seq.gen 17 r (fr (by decide +kernel))) (fr (by decide +kernel))

def range : Tree (imp (law segments) (bounded segments)) := by
  have h : Seq [law segments] (law segments) := Seq.top
  have r : Seq [law segments] (imp (edge segments 15 17) (mem 17 D)) :=
    Seq.intro (h.spec.spec.first.weak.mp Seq.top).first.second
  exact (Seq.gen 15 (Seq.gen 17 r (fr (by decide +kernel)))
    (fr (by decide +kernel))).intro.proof

def derive : Tree (imp (LevelQuery.cells D) result) := by
  have d : Seq [LevelQuery.cells D] result := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _
      (fr (by decide +kernel)) (by decide +kernel)
    have r : Seq ctx (bounded 53) :=
      ((Seq.mp.liftTree (Tree.generalize segments range)).inst 53 (by decide +kernel)).mp laws
    let n := all segments (neg (conj (law segments) (bounded segments)))
    have h : Seq (n::ctx) n := Seq.top
    exact Seq.deny (Seq.pair laws r).weak (h.inst 53 (by decide +kernel))
  exact d.intro.proof

#check derive
#print axioms derive

end LTF.C.Hilbert.SegmentGraph

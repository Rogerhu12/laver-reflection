import LTF.C.Alpha
import LTF.C.DescentProof

/-!
# Two presentations of a graph entry

One test writes the singleton as an unordered pair with coincident
coordinates. It also binds both intermediate sets before testing either
of them. The proof preserves the three witnesses and uses only logic.
-/
namespace LTF.C.Hilbert.EntryCanon
open Formula
open Restriction (unordered)
open Descent (edge)

def query (f i a : Nat) :=
  ex 16 (conj (mem 16 f) (ex 17 (ex 18 (conj (Restriction.unordered 17 i i 19)
    (conj (Restriction.unordered 18 i a 19) (Restriction.unordered 16 17 18 19))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def twice := unordered 8 21 21 10
private def once := singleton 8 21 10
private def rest := conj (unordered 9 21 22 11) (unordered 7 8 9 12)
private def together := ex 9 (conj twice rest)
private def separate := conj once (ex 9 rest)
private def input := conj (mem 7 20) (ex 8 together)
private def output := conj (mem 7 20) (ex 8 separate)
private def aligned := ex 7 input

private def contract {Γ : List Formula} {p : Formula}
    (h : Seq Γ (imp (neg p) p)) : Seq Γ p := Seq.raa (h.weak.mp Seq.top) Seq.top

/-- Replace a repeated coordinate by a singleton test. -/
private def toSingle : Tree (imp twice once) := by
  have h : Seq [twice] twice := Seq.top
  have d : Seq [twice] once := by
    apply Seq.gen 10 _ (fresh (by decide))
    exact Seq.pair (Seq.intro (contract (h.spec.first.weak.mp Seq.top)))
      (Seq.intro (h.spec.second.weak.mp (Seq.intro Seq.top.weak)))
  exact d.intro.proof

private def fromSingle : Tree (imp once twice) := by
  have h : Seq [once] once := Seq.top
  have d : Seq [once] twice := by
    apply Seq.gen 10 _ (fresh (by decide))
    exact Seq.pair (Seq.intro (Seq.intro (h.spec.first.weak.weak.mp Seq.top.weak)))
      (Seq.intro (h.spec.second.weak.mp (contract Seq.top)))
  exact d.intro.proof

private def pullOut : Tree (imp together separate) := by
  have d : Seq [together] separate := by
    have t : Seq [together] together := Seq.top
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have v : Seq [conj twice rest,together] (conj twice rest) := Seq.top
    exact Seq.pair ((Seq.mp.liftTree toSingle).mp v.first) (Seq.witness 9 v.second)
  exact d.intro.proof

private def pushIn : Tree (imp separate together) := by
  have d : Seq [separate] together := by
    have t : Seq [separate] separate := Seq.top
    apply Seq.obtainEx t.second _ (fresh (by decide)) (by decide)
    exact Seq.witness 9 (Seq.pair ((Seq.mp.liftTree fromSingle).mp t.first.weak) Seq.top)
  exact d.intro.proof

private def forward : Seq [] (imp (query 20 21 22) (edge 20 21 22)) := by
  apply Seq.intro
  have q : Seq [query 20 21 22] (query 20 21 22) := Seq.top
  have r : Seq [query 20 21 22] aligned := Alpha.convert q (by decide)
  apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
  have a : Seq [input,query 20 21 22] input := Seq.top
  apply Seq.obtainEx a.second _ (fresh (by decide)) (by decide)
  exact Seq.witness 7 (Seq.pair a.first.weak
    (Seq.witness 8 ((Seq.mp.liftTree pullOut).mp Seq.top)))

private def reverse : Seq [] (imp (edge 20 21 22) (query 20 21 22)) := by
  apply Seq.intro
  have t : Seq [edge 20 21 22] (ex 7 output) := Seq.top
  have r : Seq [edge 20 21 22] aligned := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have a : Seq [output,edge 20 21 22] output := Seq.top
    apply Seq.obtainEx a.second _ (fresh (by decide)) (by decide)
    exact Seq.witness 7 (Seq.pair a.first.weak
      (Seq.witness 8 ((Seq.mp.liftTree pushIn).mp Seq.top)))
  exact Alpha.convert r (by decide)

/-- The parameter slots are graph 20, input 21 and output 22. -/
def canonical : Tree (iff (query 20 21 22) (Descent.edge 20 21 22)) :=
  (Seq.pair forward reverse).proof

end LTF.C.Hilbert.EntryCanon

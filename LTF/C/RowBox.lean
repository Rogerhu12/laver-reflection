import LTF.C.TraceCarrier
import LTF.C.RankPower
import LTF.C.PairEnvelope

/-!
One member of the ambient level contains the ordered pairs for
all rows. The first power bound above D contains every carrier
trace. The next two contain the inner and outer unordered pairs.
-/
namespace LTF.C.Hilbert.RowBox
open Formula
open TraceProduct (domainFacts ambient)
open TraceCarrier (law eligible)
open Height (D)
open Stage (elt)
open EntryCanon (query)
open Ordered (op)
open RankPower (cover)
open RankRule (sub)

def power := RankPower.result.change 31 41
def rows (z : Nat) := all 47 (all 48
  (imp (conj (elt 47) (elt 48)) (query z 47 48)))
def result := ex 61 (conj (mem 61 41) (rows 61))

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def chain := conj (cover 59 60) (cover 60 61)
private def coords := conj (mem 47 59) (mem 48 59)
private def bounds := conj (cover D 59) chain
private def data := conj domainFacts (conj law (conj ambient bounds))

private def envelope : Tree (imp chain (imp coords (imp (op 16 47 48) (mem 16 61)))) := by
  let t := Tree.generalize 60 (Tree.generalize 61 (Tree.generalize 62
    (Tree.generalize 34 (Tree.generalize 37 (Tree.generalize 38 PairEnvelope.boundPair)))))
  have a : Seq [] (imp chain (imp coords (imp (op 16 47 48) (mem 16 61)))) :=
    ((((((Seq.mp.liftTree t).inst 59 (by decide)).inst 60 (by decide)).inst
      61 (by decide)).inst 16 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  exact a.proof

private def place (x : Nat) := imp (elt x) (conj (mem x 59) (mem x 41))

private def carrierBound : Tree (imp data (place 47)) := by
  let Γ := [elt 47,data]
  have h : Seq Γ data := Seq.top.weak
  have l : Seq Γ (iff (elt 47) (eligible 47)) :=
    h.second.first.inst 47 (by decide +kernel)
  have t := ((Seq.mp.liftTree TraceProduct.subset).mp h.first).mp (l.first.mp Seq.top).first
  have c : Seq Γ (imp (sub 47 D) (mem 47 59)) :=
    h.second.second.second.first.inst 47 (by decide)
  have a := h.second.second.first
  have z : Seq Γ (imp (all 34 (imp (mem 34 47) (mem 34 D))) (mem 47 41)) :=
    ((a.second.second.inst D (by decide)).mp a.second.first).inst 47 (by decide)
  have x := c.mp (Seq.gen 16 (t.inst 16 (by decide)) (fr (by decide +kernel)))
  have y := z.mp (Seq.gen 34 (t.inst 34 (by decide)) (fr (by decide +kernel)))
  exact (Seq.pair x y).intro.intro.proof

/-- First obtain a pair object in the ambient level, then prove
membership of that very object in the third power bound. -/
private def allPairs : Tree (imp data (rows 61)) := by
  let Γ := [conj (elt 47) (elt 48),data]
  have h : Seq Γ data := Seq.top.weak
  have p : Seq Γ (conj (elt 47) (elt 48)) := Seq.top
  have f := (Seq.mp.liftTree carrierBound).mp h
  have g : Seq Γ (place 48) :=
    ((Seq.mp.liftTree (Tree.generalize 47 carrierBound)).inst 48 (by decide +kernel)).mp h
  have x := f.mp p.first
  have y := g.mp p.second
  have z : Seq Γ (query 41 47 48) :=
    ((h.second.second.first.first.inst 47 (by decide)).inst 48
      (by decide)).mp (Seq.pair x.second y.second)
  have k := ((Seq.mp.liftTree envelope).mp h.second.second.second.second).mp
    (Seq.pair x.first y.first)
  have d : Seq Γ (query 61 47 48) := by
    apply Seq.obtainEx z _ (fr (by decide +kernel)) (by decide)
    let w := conj (mem 16 41) (op 16 47 48)
    have u : Seq (w::Γ) w := Seq.top
    exact Seq.witness 16 (Seq.pair (k.weak.mp u.second) u.second)
  have q := Seq.gen 48 d.intro (fr (by decide +kernel))
  exact (Seq.gen 47 q (fr (by decide +kernel))).intro.proof

private def firstBound := conj (mem 59 41) (cover D 59)
private def secondBound := conj (mem 60 41) (cover 59 60)
private def thirdBound := conj (mem 61 41) (cover 60 61)
private def ctx := [power,ambient,law,domainFacts]

private def enter : Seq (thirdBound::secondBound::firstBound::ctx) result := by
  let Γ := thirdBound::secondBound::firstBound::ctx
  have t : Seq Γ thirdBound := Seq.top
  have s : Seq Γ secondBound := Seq.top.weak
  have f : Seq Γ firstBound := Seq.top.weak.weak
  have a : Seq Γ ambient := Seq.top.weak.weak.weak.weak
  have l : Seq Γ law := Seq.top.weak.weak.weak.weak.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak.weak.weak.weak.weak
  have b : Seq Γ bounds := Seq.pair f.second (Seq.pair s.second t.second)
  have u : Seq Γ data := Seq.pair d (Seq.pair l (Seq.pair a b))
  exact Seq.witness 61 (Seq.pair t.first ((Seq.mp.liftTree allPairs).mp u))

def derive : Tree (imp domainFacts (imp law (imp ambient (imp power result)))) := by
  have p : Seq ctx power := Seq.top
  have a : Seq ctx ambient := Seq.top.weak
  have x : Seq ctx (ex 59 firstBound) :=
    Alpha.convert ((p.inst D (by decide)).mp a.second.first) (by decide +kernel)
  have d : Seq ctx result := by
    apply Seq.obtainEx x _ (fr (by decide +kernel)) (by decide)
    have f : Seq (firstBound::ctx) firstBound := Seq.top
    have y : Seq (firstBound::ctx) (ex 60 secondBound) :=
      Alpha.convert ((p.inst 59 (by decide)).weak.mp f.first) (by decide +kernel)
    apply Seq.obtainEx y _ (fr (by decide +kernel)) (by decide)
    have s : Seq (secondBound::firstBound::ctx) secondBound := Seq.top
    exact Seq.obtainEx (p.spec.weak.weak.mp s.first) enter
      (fr (by decide +kernel)) (by decide)
  exact d.intro.intro.intro.intro.proof

def tape : Checked (imp domainFacts (imp law (imp ambient (imp power result)))) :=
  compile derive

#check tape
#print axioms tape

end LTF.C.Hilbert.RowBox

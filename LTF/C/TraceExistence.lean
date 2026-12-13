import LTF.C.TraceUnit

/-!
# Realizing traces in the carrier

First separate a raw graph on D by the query for membership in a value
of F. Then restrict to D² by the same separation used for descent. This
also yields a carrier unit when a graph in the pool acts identically on D.
-/
namespace LTF.C.Hilbert.TraceExistence
open Formula
open Height (D F B T tests cell clean describes memberOfValue cut inSquare pool)
open Descent (edge I)
open EntryCanon (query)
open Ordered (op)
open TraceCarrier (law eligible)
open Stage (elt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def lookupAt (x y : Nat) := ex 18 (conj (edge F x 18) (mem y 18))
private def entry (w x y : Nat) := conj (op w x y) (lookupAt x y)
private def keepAt (w : Nat) := ex 35 (ex 36 (entry w 35 36))
private def mask := keepAt 0
private def defining := all 0 (iff (mem 0 B) (conj (mem 0 D) mask))
private def fits := conj (mem 47 D) (mem 48 D)
private def ctx := [fits,defining,LevelQuery.cells D]

private def separate : Tree (ex B defining) := by
  let s := all mask.domain (ex mask.subset mask.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation mask))⟩
  have z : Seq [] (ex 42 (all 0 (iff (mem 0 42) (conj (mem 0 D) mask)))) :=
    h.inst D (by decide +kernel)
  exact (Alpha.convert z (q := ex B defining) (by decide +kernel)).proof

private def pack : Tree (imp (entry 16 47 48) (keepAt 16)) := by
  have e : Seq [entry 16 35 36] (entry 16 35 36) := Seq.top
  let u := Tree.generalize 35 (Tree.generalize 36
    (Seq.witness 35 (Seq.witness 36 e)).intro.proof)
  have h : Seq [] (imp (entry 16 47 48) (keepAt 16)) :=
    ((Seq.mp.liftTree u).inst 47 (by decide +kernel)).inst 48 (by decide +kernel)
  exact h.proof

private def coords : Tree (imp (op 16 35 36) (imp (op 16 47 48)
    (conj (eq 35 47) (eq 36 48)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 35 36) (imp (op 16 47 48)
      (conj (eq 35 47) (eq 36 48)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 35 (by decide)).inst
      36 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  exact h.proof

private def atPair : Seq ctx (iff (mem 16 B) (conj (mem 16 D) (keepAt 16))) :=
  (Seq.top.weak : Seq ctx defining).inst 16 (by decide)

private def read : Seq (query B 47 48::ctx) (lookupAt 47 48) := by
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 B) (op 16 47 48)
  let Γ := p::query B 47 48::ctx
  have w : Seq Γ p := Seq.top
  apply Seq.obtainEx (atPair.first.weak.weak.mp w.first).second _
    (fresh (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let v := entry 16 35 36
  have b : Seq (v::ex 36 v::Γ) v := Seq.top
  have e := ((Seq.mp.liftTree coords).mp b.first).mp w.second.weak.weak
  have t : Seq (v::ex 36 v::Γ) (lookupAt 47 36) := eqMove e.first b.second (by decide)
  exact eqMove e.second t (by decide)

private def write : Seq (lookupAt 47 48::ctx) (query B 47 48) := by
  let Γ := lookupAt 47 48::ctx
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak.weak
  have t : Seq Γ (query D 47 48) :=
    ((h.inst 47 (by decide)).inst 48 (by decide)).mp Seq.top.weak
  apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 D) (op 16 47 48)
  have z : Seq (p::Γ) p := Seq.top
  have w := (Seq.mp.liftTree pack).mp (Seq.pair z.second Seq.top.weak)
  exact Seq.witness 16 (Seq.pair (atPair.second.weak.weak.mp
    (Seq.pair z.first w)) z.second)

private def describe : Seq [defining,LevelQuery.cells D] (describes D B F) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have a : Seq ctx (iff (query B 47 48) (edge B 47 48)) :=
    (((Seq.mp.liftTree u).inst B (by decide)).inst 47 (by decide)).inst 48 (by decide)
  have b : Seq ctx (iff (edge B 47 48) (lookupAt 47 48)) := Seq.pair
    (Seq.intro (read.intro.weak.mp (a.second.weak.mp Seq.top)))
    (Seq.intro (a.first.weak.mp write))
  have c := Seq.gen 47 (Seq.gen 48 b.intro (fresh (by decide))) (fresh (by decide))
  have d : Seq [defining,LevelQuery.cells D]
      (imp (inSquare D) (iff (cell B) (memberOfValue F))) :=
    (c.inst 15 (by decide)).inst 16 (by decide)
  exact Seq.gen 15 (Seq.gen 16 d (fresh (by decide))) (fresh (by decide))

private def chain {Γ : List Formula} {p q r : Formula}
    (a : Seq Γ (tests D (iff p q))) (b : Seq Γ (tests D (iff q r)))
    (f : Fresh 15 Γ) (g : Fresh 16 Γ) : Seq Γ (tests D (iff p r)) := by
  apply Seq.gen 15 _ f
  apply Seq.gen 16 _ g
  apply Seq.intro
  have u : Seq (inSquare D::Γ) (iff p q) := a.weak.spec.spec.mp Seq.top
  have v : Seq (inSquare D::Γ) (iff q r) := b.weak.spec.spec.mp Seq.top
  exact Seq.pair (Seq.intro (v.first.weak.mp (u.first.weak.mp Seq.top)))
    (Seq.intro (u.second.weak.mp (v.second.weak.mp Seq.top)))

def exactTrace := conj (clean T) (describes D T F)

private def restrict : Seq [defining,LevelQuery.cells D] (ex T exactTrace) := by
  apply Seq.obtainEx (separationAt cut) _ (fresh (by decide)) (by decide)
  let Γ := [cut.defining,defining,LevelQuery.cells D]
  have h : Seq Γ cut.defining := Seq.top
  have u := (Seq.mp.liftTree Height.visible.intro.proof).mp h
  have v := (Seq.mp.liftTree Height.proper.intro.proof).mp h
  exact Seq.witness T (Seq.pair v
    (chain u describe.weak (fresh (by decide)) (fresh (by decide))))

def derive : Tree (imp (LevelQuery.cells D) (ex T exactTrace)) := by
  have h : Seq [LevelQuery.cells D] (ex T exactTrace) :=
    Seq.obtainEx (Seq.mp.liftTree separate) restrict (fresh (by decide)) (by decide)
  exact h.intro.proof

def idMap := all 15 (imp (mem 15 D)
  (all 18 (iff (edge F 15 18) (eq 18 15))))

def evaluate : Tree (imp idMap
    (tests D (iff (memberOfValue F) (mem 16 15)))) := by
  let Γ := [inSquare D,idMap]
  have h : Seq Γ idMap := Seq.top.weak
  have g := h.spec.mp Seq.top.first
  have f : Seq (memberOfValue F::Γ) (mem 16 15) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (edge F 15 18) (mem 16 18)
    have a : Seq (p::memberOfValue F::Γ) p := Seq.top
    exact eqMove (g.spec.first.weak.weak.mp a.first) a.second (by decide)
  have r : Seq (mem 16 15::Γ) (memberOfValue F) := by
    have e : Seq Γ (edge F 15 15) := (g.inst 15 (by decide)).second.mp (Seq.ax (.refl 15))
    let a := all 18 (neg (conj (edge F 15 18) (mem 16 18)))
    have n : Seq (a::mem 16 15::Γ) a := Seq.top
    exact Seq.deny (Seq.pair e.weak Seq.top).weak (n.inst 15 (by decide))
  have v := Seq.gen 16 (Seq.pair f.intro r.intro).intro (fresh (by decide))
  exact (Seq.gen 15 v (fresh (by decide))).intro.proof

def unitResult := ex I (conj (elt I) TraceUnit.identity)

def unit : Tree (imp (LevelQuery.cells D) (imp law
    (imp (mem F pool) (imp idMap unitResult)))) := by
  let Γ := [idMap,mem F pool,law,LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak.weak
  have l : Seq Γ law := Seq.top.weak.weak
  have p : Seq Γ (mem F pool) := Seq.top.weak
  have k := (Seq.mp.liftTree evaluate).mp (Seq.top : Seq Γ idMap)
  have r : Seq Γ unitResult := by
    apply Seq.obtainEx ((Seq.mp.liftTree derive).mp h) _ (fresh (by decide)) (by decide)
    have a : Seq (exactTrace::Γ) exactTrace := Seq.top
    have b : Seq Γ (iff (elt T) (eligible T)) := l.inst T (by decide +kernel)
    have e := b.second.weak.mp (Seq.pair a.first
      (Seq.witness F (Seq.pair p.weak a.second)))
    have w := chain a.second k.weak (fresh (by decide)) (fresh (by decide))
    let n := all I (neg (conj (elt I) TraceUnit.identity))
    have z : Seq (n::exactTrace::Γ) n := Seq.top
    exact Seq.deny (Seq.pair e w).weak (z.inst T (by decide))
  exact r.intro.intro.intro.intro.proof

def traceTape : Checked (imp (LevelQuery.cells D) (ex T exactTrace)) := compile derive
def unitTape : Checked (imp (LevelQuery.cells D) (imp law
    (imp (mem F pool) (imp idMap unitResult)))) := compile unit

#check traceTape
#print axioms traceTape
#check unitTape
#print axioms unitTape
end LTF.C.Hilbert.TraceExistence

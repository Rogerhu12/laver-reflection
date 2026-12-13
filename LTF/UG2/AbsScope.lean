import LTF.UG2.Space
import LTF.UG2.RelativeWitness

/-! G14. Bounded quantifiers with two witnesses. The bounds
for the unrelativized witnesses may depend on the entire matrix. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def here (x : Nat) := mem x 250
def bothHere (x y : Nat) := conj (here x) (here y)
def reads (p : Formula) := iff p (rel 250 p)

def region := space 250

def downAt (a b : Nat) := imp region (imp (here a) (imp (mem b a) (here b)))
def down : Seq [] (all 254 (all 255 (downAt 254 255))) := by
  have h : Seq [here 254,region] region := Seq.top.weak
  have t := (h.first.first.inst 254 (by decide)).mp Seq.top
  have v : Seq [here 254,region] (imp (mem 255 254) (here 255)) := t.inst 255 (by decide)
  exact ⟨.generalize 254 (.generalize 255 v.intro.intro.proof)⟩

variable {Γ : List Formula} {i j : Nat} {p q : Formula}

def twoEx (i j : Nat) (fi : Fresh i Γ) (fj : Fresh j Γ)
    (free : (here i).occurs j = false) (h : Seq (p::Γ) (bothHere i j))
    (e : Seq (bothHere i j::Γ) (reads p)) : Seq Γ (reads (ex i (ex j p))) := by
  let x := ex i (ex j p)
  let a := conj (here i) (rel 250 (ex j p))
  let b := conj (here j) (rel 250 p)
  have xi : x.occurs i = false := by simp [x,ex,occurs]
  have xj : x.occurs j = false := by simp [x,ex,occurs]
  have ri : (rel 250 x).occurs i = false := by simp [x,ex,rel,occurs]
  have rj : (rel 250 x).occurs j = false := by
    simp only [here,occurs] at free
    simp [x,ex,rel,occurs,free]
  have f : Seq (x::Γ) (rel 250 x) := by
    apply Seq.obtainEx Seq.top _ (fi.cons xi) ri
    apply Seq.obtainEx Seq.top _ ((fj.cons xj).cons (by simp [ex,occurs])) rj
    have d : Seq (p::ex j p::x::Γ) (bothHere i j) := h.intro.weak.weak.weak.mp Seq.top
    have u := (e.intro.weak.weak.weak.mp d).first.mp Seq.top
    exact witnessRel i d.first (witnessRel j d.second u)
  have g : Seq (rel 250 x::Γ) x := by
    apply obtainRel (i := i) (p := rel 250 (ex j p)) Seq.top _ (fi.cons ri) xi
    have s : Seq (a::rel 250 x::Γ) a := Seq.top
    have f' : a.occurs j = false := by simp [a,free,occurs,ex,rel,conj]
    apply obtainRel (i := j) (p := rel 250 p) s.second _ ((fj.cons rj).cons f') xj
    have t : Seq (b::a::rel 250 x::Γ) b := Seq.top
    have z := (e.intro.weak.weak.weak.mp (Seq.pair s.first.weak t.first)).second.mp t.second
    exact Seq.witness i (Seq.witness j z)
  exact Seq.pair f.intro g.intro

def twoAll (i j : Nat) (fi : Fresh i Γ) (fj : Fresh j Γ)
    (free : (here i).occurs j = false) (h : Seq (p::Γ) (bothHere i j))
    (e : Seq (bothHere i j::Γ) (reads p)) (u : Seq (p::Γ) (reads q)) :
    Seq Γ (reads (all i (all j (imp p q)))) := by
  let x := all i (all j (imp p q))
  have xi : x.occurs i = false := by simp [x,occurs]
  have xj : x.occurs j = false := by simp [x,occurs]
  have ri : (rel 250 x).occurs i = false := by simp [x,rel,occurs]
  have rj : (rel 250 x).occurs j = false := by
    simp only [here,occurs] at free
    simp [x,ex,rel,occurs,free]
  have f : Seq (x::Γ) (rel 250 x) := by
    let Δ := rel 250 p::here j::here i::x::Γ
    have a : Seq Δ x := Seq.top.weak.weak.weak
    have b : Seq Δ (bothHere i j) := Seq.pair Seq.top.weak.weak Seq.top.weak
    have d := (e.intro.weak.weak.weak.weak.mp b).second.mp Seq.top
    have z := (u.intro.weak.weak.weak.weak.mp d).first.mp (a.spec.spec.mp d)
    have v := Seq.gen j z.intro.intro ((fj.cons xj).cons free)
    exact Seq.gen i v.intro (fi.cons xi)
  have g : Seq (rel 250 x::Γ) x := by
    have a : Seq (p::rel 250 x::Γ) (rel 250 x) := Seq.top.weak
    have b : Seq (p::rel 250 x::Γ) (bothHere i j) := h.intro.weak.weak.mp Seq.top
    have d := (e.intro.weak.weak.mp b).first.mp Seq.top
    have z := (u.intro.weak.weak.mp Seq.top).second.mp
      (((a.spec.mp b.first).spec.mp b.second).mp d)
    exact Seq.gen i (Seq.gen j z.intro (fj.cons rj)) (fi.cons ri)
  exact Seq.pair f.intro g.intro

end LTF.UG2.Absolute

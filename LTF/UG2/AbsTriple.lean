import LTF.UG2.AbsScope

/-! Guard triples used by the code constructors and truth clauses.
The guard itself is compared only after all three bounds are known. -/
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

def allHere (i j k : Nat) := conj (here i) (bothHere j k)

variable {Γ : List Formula} {p q : Formula}

def threeAll (i j k : Nat) (fi : Fresh i Γ) (fj : Fresh j Γ) (fk : Fresh k Γ)
    (a : (here i).occurs j = false) (b : (here i).occurs k = false)
    (c : (here j).occurs k = false)
    (h : Seq (p::Γ) (allHere i j k))
    (e : Seq (allHere i j k::Γ) (reads p)) (u : Seq (p::Γ) (reads q)) :
    Seq Γ (reads (all i (all j (all k (imp p q))))) := by
  let x := all i (all j (all k (imp p q)))
  have xi : x.occurs i = false := by simp [x,occurs]
  have xj : x.occurs j = false := by simp [x,occurs]
  have xk : x.occurs k = false := by simp [x,occurs]
  have ri : (rel 250 x).occurs i = false := by simp [x,rel,occurs]
  have rj : (rel 250 x).occurs j = false := by
    simp only [here,occurs] at a
    simp [x,rel,occurs,a]
  have rk : (rel 250 x).occurs k = false := by
    simp only [here,occurs] at b c
    simp [x,rel,occurs,b,c]
  have f : Seq (x::Γ) (rel 250 x) := by
    let Δ := rel 250 p::here k::here j::here i::x::Γ
    have t : Seq Δ x := Seq.top.weak.weak.weak.weak
    have d : Seq Δ (allHere i j k) :=
      Seq.pair Seq.top.weak.weak.weak (Seq.pair Seq.top.weak.weak Seq.top.weak)
    have m := (e.intro.weak.weak.weak.weak.weak.mp d).second.mp Seq.top
    have z := (u.intro.weak.weak.weak.weak.weak.mp m).first.mp (t.spec.spec.spec.mp m)
    have w := Seq.gen k z.intro.intro (((fk.cons xk).cons b).cons c)
    have v := Seq.gen j w.intro ((fj.cons xj).cons a)
    exact Seq.gen i v.intro (fi.cons xi)
  have g : Seq (rel 250 x::Γ) x := by
    have t : Seq (p::rel 250 x::Γ) (rel 250 x) := Seq.top.weak
    have d : Seq (p::rel 250 x::Γ) (allHere i j k) := h.intro.weak.weak.mp Seq.top
    have m := (e.intro.weak.weak.mp d).first.mp Seq.top
    have z := (u.intro.weak.weak.mp Seq.top).second.mp
      ((((t.spec.mp d.first).spec.mp d.second.first).spec.mp d.second.second).mp m)
    exact Seq.gen i (Seq.gen j (Seq.gen k z.intro (fk.cons rk)) (fj.cons rj)) (fi.cons ri)
  exact Seq.pair f.intro g.intro

def oneEx (i : Nat) (f : Fresh i Γ) (h : Seq (p::Γ) (here i)) (e : Seq (here i::Γ) (reads p)) :
    Seq Γ (reads (ex i p)) := by
  have r : Seq (ex i p::Γ) (rel 250 (ex i p)) := by
    apply Seq.obtainEx Seq.top _ (f.cons (by simp [ex,occurs])) (by simp [ex,rel,occurs])
    have a : Seq (p::ex i p::Γ) (here i) := h.intro.weak.weak.mp Seq.top
    exact witnessRel i a ((e.intro.weak.weak.mp a).first.mp Seq.top)
  have s : Seq (rel 250 (ex i p)::Γ) (ex i p) := by
    apply obtainRel (i := i) (p := rel 250 p) Seq.top _ (f.cons (by simp [ex,rel,occurs]))
      (by simp [ex,occurs])
    have a : Seq (conj (here i) (rel 250 p)::rel 250 (ex i p)::Γ) (here i) := Seq.top.first
    exact Seq.witness i ((e.intro.weak.weak.mp a).second.mp Seq.top.second)
  exact Seq.pair r.intro s.intro

end LTF.UG2.Absolute

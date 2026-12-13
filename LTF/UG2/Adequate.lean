import LTF.UG2.BindingFresh

/-! Verify that internal tuple evaluation agrees with the relativized
formula. In one direction choose an actual updated assignment. In the
other read the entry of an arbitrary assignment satisfying agreesOff. -/
namespace LTF.UG2.Bindings
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Alphabet (names key)
open Sat (legal eval ports)
open Relativize (rel)
open AtomicClause (maps)
open EntryCanon (query)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {p q : Formula} {b s t v r i : Nat}

private def fwd (hb : 500 ≤ b) (hv : v = 3 ∨ v = 4)
    (k : ports s t) (hi : i ∈ names) (legalBody : legal p) (d : Adequate p b v r) :
    Rule (needs (all i p) b s v)
      (imp (eval (all i p) s t v r) (rel v (render b (all i p)))) := by
  let n := needs (all i p) b s v
  let a := eval (all i p) s t v r
  let g := conj (maps t 6 v) (Assignment.off (key i) s t)
  let Γ := [mem (b+i) v,a,n]
  have h : Bind Γ (all i p) b s v := extract Seq.top.weak.weak
  have w : Seq Γ a := Seq.top.weak
  have m := (Seq.mp.liftTree (Alphabet.memKey i hi)).mp h.alpha
  have z := AdaptKeys.update s t v (b+i) i k hv hi (by omega)
  have y := (Seq.mp.liftTree z).mp (Seq.pair h.function (Seq.pair m Seq.top))
  have u : Seq Γ (rel v (render b p)) := by
    have kt := k
    unfold ports at kt
    have ft : Fresh t Γ := by
      have f := tupleFresh (all i p) k hb hv
      simp [Γ,a,n,Fresh,eval,CodeLaws.matrix,occurs,f,
        show t ≠ b+i by omega,show t ≠ v by omega]
    apply Seq.obtainEx y _ ft (valuesFree _ hb (by omega) (by omega))
    let j := conj (maps t 6 v) (conj (Assignment.off (key i) s t) (env b t i))
    have e : Seq (j::Γ) j := Seq.top
    have l := adjusted i hi hb k h.weak e.first e.second.first e.second.second
    have f := w.weak.spec.mp (Seq.pair e.first e.second.first)
    exact (applyAt d (reversePorts k) l).first.mp f
  have ka := k
  unfold ports at ka
  have f : Fresh (b+i) [a,n] := by
    have v0 := argumentFresh p i k hb hv
    have a0 := Sat.quiet (highUnused (x := b+i) (by omega)) (all i p)
      ⟨hi,legalBody⟩ (s := s) (t := t) (v := v) (r := r) (by omega) (by omega)
    simp [Fresh,a,n,v0,a0]
  exact (Seq.gen (b+i) u.intro f).intro.intro.proof

private def rev (hb : 500 ≤ b) (hv : v = 3 ∨ v = 4)
    (k : ports s t) (hi : i ∈ names) (l : legal p) (d : Adequate p b v r) :
    Rule (needs (all i p) b s v)
      (imp (rel v (render b (all i p))) (eval (all i p) s t v r)) := by
  let n := needs (all i p) b s v
  let a := rel v (render b (all i p))
  let g := conj (maps t 6 v) (Assignment.off (key i) s t)
  let Γ := [g,a,n]
  have kt := k
  unfold ports at kt
  have h : Bind Γ (all i p) b s v := extract Seq.top.weak.weak
  have w : Seq Γ a := Seq.top.weak
  have z : Seq Γ g := Seq.top
  have m := (Seq.mp.liftTree (Alphabet.memKey i hi)).mp h.alpha
  have o := AdaptKeys.value t v (b+i) i (by omega) hv hi (by omega)
  have y := ((Seq.mp.liftTree o).mp z.first).mp m
  have u : Seq Γ (eval p t s v r) := by
    have f : Fresh (b+i) Γ := by
      have n0 := argumentFresh p i k hb hv
      have m0 := Sat.mapFree (x := b+i) (s := t) (v := v) (by omega) (by omega) (by omega)
      have o0 := Sat.offFree (x := b+i) (s := s) (t := t) (i := key i)
        (by omega) (by omega) (by omega) (Sat.apart hi (highUnused (by omega)))
      simp [Γ,Fresh,g,a,n,render,rel,occurs,conj,m0,o0,n0]
    apply Seq.obtainEx y _ f (evalFresh p (reversePorts k) (by omega) hv l)
    let j := conj (mem (b+i) v) (env b t i)
    have e : Seq (j::Γ) j := Seq.top
    have bnd := adjusted i hi hb k h.weak z.first.weak z.second.weak e.second
    exact (applyAt d (reversePorts k) bnd).second.mp (w.weak.spec.mp e.first)
  have f : Fresh t [a,n] := by
    have n0 := tupleFresh (all i p) k hb hv
    have a0 := valuesFree (all i p) hb (show t < 500 by omega) (show t ≠ v by omega)
    simp [Fresh,a,n,n0,a0]
  exact (Seq.gen t u.intro f).intro.intro.proof

def adequacy (p : Formula) (l : legal p) (b v r : Nat) (hb : 500 ≤ b)
    (hv : v = 3 ∨ v = 4) : Adequate p b v r := by
  cases p with
  | eq i j =>
    intro s t k
    have h : Bind [needs (eq i j) b s v] (eq i j) b s v := extract Seq.top
    have ht := k
    unfold ports at ht
    have a := AdaptAtom.equals s v (b+i) (b+j) i j (by omega) hv (by omega) (by omega)
    have d := (Seq.mp.liftTree a).mp h.function
    exact ((d.mp (h.seen i l.1 (by simp [occurs]))).mp
      (h.seen j l.2 (by simp [occurs]))).intro.proof
  | mem i j =>
    intro s t k
    have h : Bind [needs (mem i j) b s v] (mem i j) b s v := extract Seq.top
    have ht := k
    unfold ports at ht
    have a := AdaptAtom.contains s v (b+i) (b+j) i j (by omega) hv (by omega) (by omega)
    have d := (Seq.mp.liftTree a).mp h.function
    exact ((d.mp (h.seen i l.1 (by simp [occurs]))).mp
      (h.seen j l.2 (by simp [occurs]))).intro.proof
  | neg p =>
    intro s t k
    have h : Bind [needs (neg p) b s v] (neg p) b s v := extract Seq.top
    exact (Relativize.negative (applyAt (adequacy p l b v r hb hv) k (h.imply fun _ u => u))).intro.proof
  | imp p q =>
    intro s t k
    have h : Bind [needs (imp p q) b s v] (imp p q) b s v := extract Seq.top
    have a := applyAt (adequacy p l.1 b v r hb hv) k (h.imply fun _ z => by simp [occurs,z])
    have c := applyAt (adequacy q l.2 b v r hb hv) k (h.imply fun _ z => by simp [occurs,z])
    exact (Relativize.arrow a c).intro.proof
  | all i p =>
    intro s t k
    exact both (fwd hb hv k l.1 l.2 (adequacy p l.2 b v r hb hv)) (rev hb hv k l.1 l.2 (adequacy p l.2 b v r hb hv))

end LTF.UG2.Bindings

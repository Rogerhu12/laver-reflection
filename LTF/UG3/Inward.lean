import LTF.UG3.Relativize
import LTF.C.EntryCanon
import LTF.C.Endpoint

/-! Calculus for bounded tests. Carry transitivity as a pair of
    alpha variants. Either occurrence can then be instantiated even
    when the argument is the name of one of the quantified variables. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (Same rel)
set_option maxRecDepth 8192

variable {Γ : List Formula} {r x y i : Nat} {a b p q : Formula}

structure Space (Γ : List Formula) (r : Nat) where
  get : ∀ {x y}, Seq Γ (imp (mem y r) (imp (mem x y) (mem x r)))

def Space.weak (u : Space Γ r) : Space (a::Γ) r where
  get := u.get.weak

def Space.down (u : Space Γ r) (e : Seq Γ (mem y r)) : Seq Γ (imp (mem x y) (mem x r)) :=
  u.get.mp e

private def choose {i j : Nat} (a : Seq Γ (all i (imp (mem i r)
    (all j (imp (mem j i) (mem j r)))))) (h : i ≠ j) (e : r ≠ i) (f : r ≠ j)
    (d : y ≠ j) : Seq Γ (imp (mem y r) (imp (mem x y) (mem x r))) := by
  have u : Seq Γ (imp (mem y r) (all j (imp (mem j y) (mem j r)))) := by
    have t := a.inst y (by simp [allowed,Ne.symm d])
    simpa only [change,if_pos rfl,if_neg e,if_neg h.symm] using t
  have c := (u.weak.mp (Seq.top (p := mem y r))).inst x (by simp [allowed])
  exact Seq.intro (by simpa only [change,if_pos rfl,if_neg d,if_neg f] using c)

def space (d : Seq Γ (Endpoint.trans r)) (e : Seq Γ (transitive r))
    (h : r ≠ 40) (k : r ≠ 41) (m : r ≠ 1) (n : r ≠ 2) : Space Γ r where
  get := by
    intro x y
    by_cases f : y = 41
    · exact choose e (by decide) m n (by rw [f]; decide)
    · exact choose d (by decide) h k f

def spaceD (d : Seq Γ (Endpoint.trans 30)) : Space Γ 30 :=
  space d (Alpha.convert d (by decide)) (by decide) (by decide) (by decide) (by decide)
def spaceEta (d : Seq Γ (Endpoint.trans 91)) : Space Γ 91 :=
  space d (Alpha.convert d (by decide)) (by decide) (by decide) (by decide) (by decide)
def spaceTop (d : Seq Γ (Endpoint.trans 107)) : Space Γ 107 :=
  space d (Alpha.convert d (by decide)) (by decide) (by decide) (by decide) (by decide)

def byEq (a : Seq Γ (mem x r)) (e : r ≠ i) : Seq Γ (imp (eq i x) (mem i r)) := by
  have h : Seq [neg (mem i r),eq i x] (neg (mem x r)) := by
    have d := ((Seq.ax (Γ := [neg (mem i r),eq i x]) (.eqChange i x (neg (mem i r)) rfl)).mp Seq.top.weak).mp Seq.top
    simpa only [change,if_pos rfl,if_neg e] using d
  exact Seq.intro (Seq.raa a.weak.weak
    (((Seq.mp.liftTree h.intro.intro.proof).mp Seq.top.weak).mp Seq.top))

def either (a : Seq Γ (imp p q)) (d : Seq Γ (imp b q)) :
    Seq Γ (imp (imp (neg p) b) q) := by
  have t : Seq (neg q::imp (neg p) b::Γ) (neg p) :=
    Seq.deny (a.weak.weak.weak.mp Seq.top) Seq.top.weak
  have s : Seq (neg q::imp (neg p) b::Γ) (imp (neg p) b) := Seq.top.weak
  exact Seq.intro (Seq.raa (d.weak.weak.mp (s.mp t)) Seq.top)

def boundIff (x : Seq Γ (imp a (mem i r))) (y : Seq Γ (imp b (mem i r)))
    (fr : Fresh i Γ) : Seq Γ (Relativize.cover r i (iff a b)) := by
  let t := Relativize.inside r i (iff a b)
  have k : Seq (t::Γ) t := Seq.top
  have l : Seq (t::Γ) (imp a b) :=
    Seq.intro ((k.spec.weak.mp (x.weak.weak.mp Seq.top)).first.mp Seq.top)
  have m : Seq (t::Γ) (imp b a) :=
    Seq.intro ((k.spec.weak.mp (y.weak.weak.mp Seq.top)).second.mp Seq.top)
  exact (Seq.gen i (Seq.pair l m) (fr.cons (by simp [t,Relativize.inside,occurs]))).intro

def singletonTest (u : Space Γ r) (m : Seq Γ (mem y r)) (n : Seq Γ (mem x r))
    (e : r ≠ i) (fr : Fresh i Γ) : Same Γ r (singleton y x i) :=
  Relativize.universal (Relativize.same _) (boundIff (u.down m) (byEq n e) fr) fr

def unorderedTest {z : Nat} (u : Space Γ r) (m : Seq Γ (mem z r)) (n : Seq Γ (mem x r))
    (o : Seq Γ (mem y r)) (e : r ≠ i) (fr : Fresh i Γ) :
    Same Γ r (Restriction.unordered z x y i) :=
  Relativize.universal (Relativize.same _)
    (boundIff (u.down m) (either (byEq n e) (byEq o e)) fr) fr

end LTF.UG3.Inward

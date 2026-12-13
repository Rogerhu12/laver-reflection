import LTF.UG2.CodeSyntax
import LTF.UG2.AdaptKeys
import LTF.UG2.AdaptAtom

/-! The external slot representing a variable's value is b+i. The
internal name for that variable is a set in slot key i. Only entries
for free variables are requested. -/
namespace LTF.UG2.Bindings
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
open Alphabet (key names conditions)
open Sat (legal eval ports)
open Relativize (rel)

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def render (b : Nat) : Formula → Formula
  | .mem i j => mem (b+i) (b+j)
  | .eq i j => eq (b+i) (b+j)
  | .imp p q => imp (render b p) (render b q)
  | .neg p => neg (render b p)
  | .all i p => all (b+i) (render b p)

def env (b s i : Nat) := query s (key i) (b+i)
def pack (b s : Nat) : List Nat → Formula
  | [] => eq 6 6
  | i::is => conj (env b s i) (pack b s is)
def support (p : Formula) := names.filter (fun i => p.occurs i)

def needs (p : Formula) (b s v : Nat) :=
  conj conditions (conj (maps s 6 v) (pack b s (support p)))

structure Bind (Γ : List Formula) (p : Formula) (b s v : Nat) where
  alpha : Seq Γ conditions
  function : Seq Γ (maps s 6 v)
  seen : ∀ i, i ∈ names → p.occurs i = true → Seq Γ (env b s i)

variable {Γ : List Formula} {p q : Formula} {b s t v r i j : Nat}

def Bind.weak (e : Bind Γ p b s v) : Bind (q::Γ) p b s v :=
  ⟨e.alpha.weak,e.function.weak,fun i h g => (e.seen i h g).weak⟩

def Bind.imply (e : Bind Γ p b s v)
    (f : ∀ i, q.occurs i = true → p.occurs i = true) : Bind Γ q b s v :=
  ⟨e.alpha,e.function,fun i h g => e.seen i h (f i g)⟩

private def get {is : List Nat} (h : Seq Γ (pack b s is)) (m : i ∈ is) :
    Seq Γ (env b s i) := by
  cases is with
  | nil => simp at m
  | cons j js =>
    by_cases e : i = j
    · subst j
      exact h.first
    have k : i ∈ js := (List.mem_cons.mp m).resolve_left e
    exact get (is := js) h.second k

def extract (h : Seq Γ (needs p b s v)) : Bind Γ p b s v :=
  ⟨h.first,h.second.first,fun _ k u => get h.second.second (List.mem_filter.mpr ⟨k,u⟩)⟩

def collect (is : List Nat) (h : ∀ i, i ∈ is → Seq Γ (env b s i)) :
    Seq Γ (pack b s is) := by
  cases is with
  | nil => exact Seq.ax (.refl _)
  | cons j js =>
    exact Seq.pair (h j List.mem_cons_self) (collect js fun i m => h i (List.mem_cons_of_mem j m))

def Bind.gather (d : Bind Γ p b s v) : Seq Γ (needs p b s v) :=
  Seq.pair d.alpha (Seq.pair d.function (collect _ fun i h =>
    d.seen i (List.mem_filter.mp h).1 (List.mem_filter.mp h).2))

def agree (p : Formula) (b s t v r : Nat) :=
  iff (eval p s t v r) (rel v (render b p))

abbrev Adequate (p : Formula) (b v r : Nat) :=
  ∀ s t, ports s t → Rule (needs p b s v) (agree p b s t v r)

def applyAt (d : Adequate p b v r) (k : ports s t) (h : Bind Γ p b s v) :
    Seq Γ (agree p b s t v r) :=
  (Seq.mp.liftTree (d s t k)).mp h.gather

def adjusted (i : Nat) (h : i ∈ names) (hb : 500 ≤ b) (k : ports s t)
    (m : Bind Γ (all i p) b s v) (a : Seq Γ (maps t 6 v))
    (o : Seq Γ (Assignment.off (key i) s t)) (u : Seq Γ (env b t i)) : Bind Γ p b t v := by
  refine ⟨m.alpha,a,?_⟩
  intro j hj r
  by_cases e : j = i
  · subst j
    exact u
  have w : (all i p).occurs j = true := by simp [occurs,e,r]
  have y := m.seen j hj w
  have z := (Seq.mp.liftTree (Alphabet.neKey j i hj h e)).mp m.alpha
  have g := AdaptKeys.off s t (b+j) i j k h hj (by omega)
  exact ((Seq.mp.liftTree g).mp o).mp (Seq.pair z y)

end LTF.UG2.Bindings

import LTF.UG3.Decode
import LTF.UG3.FourTuple

/-! Only the four designated free values must be compared. Bound
    variable numbers are allowed to range over a larger initial segment. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Three (given whereAt pairs)
open AtomicClause (comparison)
open Slots (name)

def checks : Formula → List Nat → Bool
  | eq i j, l | mem i j, l => l.contains i && l.contains j
  | neg p, l => checks p l
  | imp p q, l => checks p l && checks q l
  | all i p, l => checks p (i::l)

abbrev FourFree (p : Formula) := checks p [31,32,33,34] = true

private theorem listed {p : Formula} {l : List Nat} {i : Nat}
    (d : checks p l = true) (h : p.occurs i = true) : i ∈ l := by
  induction p generalizing l with
  | eq a b | mem a b =>
    simp [checks] at d
    simp [occurs] at h
    rcases h with rfl|rfl
    · exact d.1
    · exact d.2
  | neg p hp => exact hp d h
  | imp p q hp hq =>
    simp only [checks,Bool.and_eq_true] at d
    simp [occurs] at h
    rcases h with u|u
    · exact hp d.1 u
    · exact hq d.2 u
  | all a p hp =>
    simp [occurs] at h
    have e := hp (l := a::l) d h.2
    exact Or.resolve_left (List.mem_cons.mp e) h.1

theorem allowedName {p : Formula} {i : Nat} (ok : FourFree p) (hi : p.occurs i = true) :
    Three.Name i := by
  have t := listed (l := [31,32,33,34]) (p := p) ok hi
  simpa [Three.Name] using t

def input (i : Nat) := if i = 31 then 31 else if i = 32 then 32 else if i = 33 then 33 else 34
def output (i : Nat) := input i + 10

theorem inputBounds (i : Nat) : 31 ≤ input i ∧ input i ≤ 34 := by
  unfold input
  split
  · decide
  split
  · decide
  split <;> decide

theorem outputBounds (i : Nat) : 41 ≤ output i ∧ output i ≤ 44 := by
  have := inputBounds i
  unfold output
  omega

def lowNames (l : Nat) : Names input 1024 l :=
  ⟨34,fun i => (inputBounds i).2,fun i => Or.inr (Or.inr (Or.inl (inputBounds i))),
    fun i => Or.inl (by have := inputBounds i; omega)⟩
def highNames (l : Nat) : Names output 1024 l :=
  ⟨44,fun i => (outputBounds i).2,fun i => Or.inr (Or.inr (Or.inr (Or.inl (outputBounds i)))),
    fun i => Or.inl (by have := outputBounds i; omega)⟩

def axes := conj (mem 111 6) (conj (mem 112 6) (conj (mem 113 6) (conj (mem 114 6)
  (conj (neg (eq 111 112)) (conj (neg (eq 111 113)) (conj (neg (eq 111 114))
  (conj (neg (eq 112 113)) (conj (neg (eq 112 114)) (neg (eq 113 114))))))))))
def lower := conj (maps 10 6 3) (conj (query 10 111 31) (conj (query 10 112 32)
  (conj (query 10 113 33) (query 10 114 34))))
def upper := conj (maps 11 6 4) (conj (query 11 111 41) (conj (query 11 112 42)
  (conj (query 11 113 43) (query 11 114 44))))

def assign : Rule (conj axes whereAt) (ex 10 lower) := by
  have t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 23
    (Tree.generalize 24 Three.assign)))
  have d : Seq [] (imp (conj axes whereAt) (ex 10 lower)) :=
    ((((Seq.mp.liftTree t).inst 111 (by decide +kernel)).inst 112
      (by decide +kernel)).inst 113 (by decide +kernel)).inst 114 (by decide +kernel)
  exact d.proof

def transferValues : Rule (conj given (conj axes (conj lower comparison))) upper := by
  have t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 23
    (Tree.generalize 24 Three.move)))
  have d : Seq [] (imp (conj given (conj axes (conj lower comparison))) upper) :=
    ((((Seq.mp.liftTree t).inst 111 (by decide +kernel)).inst 112
      (by decide +kernel)).inst 113 (by decide +kernel)).inst 114 (by decide +kernel)
  exact d.proof

variable {Γ : List Formula} {n : Nat} {p : Formula}

def makeAxes (h : 34 < n) (d : Indices Γ n) (a : Distinct Γ n) : Seq Γ axes := by
  have x31 := d.slot 31 (by omega)
  have x32 := d.slot 32 (by omega)
  have x33 := d.slot 33 (by omega)
  have x34 := d.slot 34 (by omega)
  have y3132 := a 31 32 (by omega) (by omega) (by decide)
  have y3133 := a 31 33 (by omega) (by omega) (by decide)
  have y3134 := a 31 34 (by omega) (by omega) (by decide)
  have y3233 := a 32 33 (by omega) (by omega) (by decide)
  have y3234 := a 32 34 (by omega) (by omega) (by decide)
  have y3334 := a 33 34 (by omega) (by omega) (by decide)
  exact Seq.pair x31 (Seq.pair x32 (Seq.pair x33 (Seq.pair x34
    (Seq.pair y3132 (Seq.pair y3133 (Seq.pair y3134
      (Seq.pair y3233 (Seq.pair y3234 y3334))))))))

def lowerAssigned (ok : FourFree p) (w : Seq Γ lower) :
    Coordinates.Assigned Γ 10 name input p := by
  intro i hi
  cases Three.slotCase i (allowedName ok hi)
  · exact w.second.first
  · exact w.second.second.first
  · exact w.second.second.second.first
  · exact w.second.second.second.second

def upperAssigned (ok : FourFree p) (w : Seq Γ upper) :
    Coordinates.Assigned Γ 11 name output p := by
  intro i hi
  cases Three.slotCase i (allowedName ok hi)
  · exact w.second.first
  · exact w.second.second.first
  · exact w.second.second.second.first
  · exact w.second.second.second.second

end LTF.UG3.Arity

import LTF.UG3.Restore

/-! Move the ambient sets away from the local variables of the
    transferred formula. Only the four free coordinates and the names
    of the two worlds change. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinates (replace)
open Three (pairs)

def atWorlds := (OpenB.elementary.change 3 300).change 4 301
def atPairs := conj (query 5 31 311) (conj (query 5 32 312)
  (conj (query 5 33 313) (query 5 34 314)))

def raised (i : Nat) := substAt 44 314 (substAt 43 313 (substAt 42 312 (substAt 41 311
  (substAt 4 301 (substAt 3 300 i)))))

variable {p q w : Formula} {v r z x y : Nat} {vals dst : Nat → Nat}

private theorem shift (p : Formula) (v z : Nat) (hx : x < z) (hy : y < z)
    (dst : Nat → Nat) (h : ∀ j, substAt x y (vals j) = dst j) :
    (realize v z vals p).allowed x y = true ∧
    (realize v z vals p).change x y = realize (substAt x y v) z dst p := by
  induction p generalizing z vals dst with
  | eq i j | mem i j =>
    have b := h i
    have d := h j
    unfold substAt at b d
    simp [realize,allowed,change,b,d]
  | neg p hp =>
    obtain ⟨a,b⟩ := hp (vals := vals) z hx hy dst h
    simp [realize,allowed,change,a,b]
  | imp p q hp hq =>
    obtain ⟨a,b⟩ := hp (vals := vals) z hx hy dst h
    obtain ⟨c,d⟩ := hq (vals := vals) z hx hy dst h
    simp [realize,allowed,change,a,b,c,d]
  | all i p hp =>
    have k : ∀ j, substAt x y (replace vals i z j) = replace dst i z j := by
      intro j
      by_cases n : i = j
      · simp [replace,substAt,n,(Nat.ne_of_lt hx).symm]
      · simpa [replace,n] using h j
    obtain ⟨a,b⟩ := hp (vals := replace vals i z) (z+1) (by omega) (by omega) (replace dst i z) k
    simp [realize,allowed,change,(Nat.ne_of_lt hx).symm,(Nat.ne_of_lt hy).symm,a,b,substAt]

def specializeAt (x y : Nat) (hx : x < 1024) (hy : y < 1024)
    (d : Rule (conj w q) (iff (realize v 1024 vals p) (realize r 1024 dst p)))
    (a : w.allowed x y = true) (b : q.allowed x y = true) :
    Rule (conj (w.change x y) (q.change x y))
      (iff (realize (substAt x y v) 1024 (fun i => substAt x y (vals i)) p)
        (realize (substAt x y r) 1024 (fun i => substAt x y (dst i)) p)) := by
  obtain ⟨g,u⟩ := shift (vals := vals) p v 1024 hx hy (fun i => substAt x y (vals i)) (fun _ => rfl)
  obtain ⟨j,t⟩ := shift (vals := dst) p r 1024 hx hy (fun i => substAt x y (dst i)) (fun _ => rfl)
  have k := (Seq.mp.liftTree (Δ := []) (.generalize x d)).inst y
    (by simp [conj,iff,allowed,g,j,a,b])
  simpa only [wrap,Rule,conj,iff,change,u,t] using k.proof

private theorem permitted {p : Formula} (d : p.bound ≤ y) : p.allowed x y = true := by
  induction p with
  | eq | mem => rfl
  | neg _ hp => exact hp d
  | imp _ _ hp hq =>
    simp only [bound] at d
    simp [allowed,hp (by omega),hq (by omega)]
  | all i _ hp =>
    simp only [bound] at d
    have e : i ≠ y := by omega
    simp [allowed,e,hp (by omega)]

private theorem absentAfter (i : Nat) (h : p.occurs x = false) (e : x ≠ y) :
    (p.change i y).occurs x = false := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp only [change]
    split <;> split <;> simp [occurs,h.1,h.2,e]
  | neg _ hp => exact hp h
  | imp p q hp hq =>
    simp [occurs] at h
    simp [change,occurs,hp h.1,hq h.2]
  | all a p hp =>
    by_cases n : x = a
    · simp [change,occurs,n]
    have d : p.occurs x = false := by simpa [occurs,n] using h
    by_cases k : a = i <;> simp [change,occurs,k,d,hp d]

private theorem outsideWorlds (h : 40 < x) (u : x ≤ 44) : atWorlds.occurs x = false := by
  have e : OpenB.elementary.occurs x = false := by
    rw [OpenB.elementary,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded x (by omega)
  exact absentAfter 4 (absentAfter 3 e (by omega)) (by omega)

private def specializePair (x y : Nat) (hx : 40 < x) (u : x ≤ 44) (hy : y < 1024)
    (d : Rule (conj atWorlds q) (iff (realize v 1024 vals p) (realize r 1024 dst p)))
    (b : q.allowed x y = true) :
    Rule (conj atWorlds (q.change x y))
      (iff (realize (substAt x y v) 1024 (fun i => substAt x y (vals i)) p)
        (realize (substAt x y r) 1024 (fun i => substAt x y (dst i)) p)) := by
  have a := vacant y (outsideWorlds hx u)
  have k := specializeAt x y (by omega) hy d a.2 b
  rw [a.1] at k
  exact k

def raiseNames (p : Formula) (ok : FourFree p) :
    Rule (conj atWorlds atPairs) (iff (realize 300 1024 (fun i => raised (input i)) p)
      (realize 301 1024 (fun i => raised (output i)) p)) := by
  have h : OpenB.elementary.bound ≤ 300 := by decide +kernel
  have a := specializeAt 3 300 (by decide) (by decide) (transfer p ok)
    (permitted h) (by decide)
  have b := specializeAt 4 301 (by decide) (by decide) a
    (permitted (changedBound h 3)) (by decide)
  have c := specializePair 41 311 (by decide) (by decide) (by decide) b (by decide +kernel)
  have d := specializePair 42 312 (by decide) (by decide) (by decide) c (by decide +kernel)
  have e := specializePair 43 313 (by decide) (by decide) (by decide) d (by decide +kernel)
  exact specializePair 44 314 (by decide) (by decide) (by decide) e (by decide +kernel)

end LTF.UG3.Arity

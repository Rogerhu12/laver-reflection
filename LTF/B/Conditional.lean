import LTF.B.Deduction

/-!
# The final implication before adjoining the fixed ZF tape

The premise ∀x U(x) is left open throughout the two successor eliminations.
Its generalisation side conditions are proved syntactically. Deduction then
discharges it, yielding a proof plan independent of the chosen input tape.
-/
namespace LTF.B
open X
namespace Conditional
open D

def premise (e s : Unary) := all 0 (upperBody e s)
def denial (s : Unary) := all 0 (imp (num 0) (neg (lit s.body)))

theorem fresh_one (e s : Unary) : (premise e s).occurs 1 = false := by
  have hn : (natAt 0).occurs 1 = false := rfl
  have hx : (plusTwoNeg e).occurs 1 = false := rfl
  simp only [premise, upperBody, occurs, hn, hx, s.closed 1 (by decide), Bool.or_self,
    Bool.and_false]

/-- Instantiating the premise and the denial at their own variables
requires no renaming of the input tape. -/
def first (e s : Unary) : D true [denial s, premise e s]
    (imp (nxt 1) (all 0 (imp (lit (succAt 1 0)) (neg (lit e.body))))) := by
  refine unpack 0 ?_ rfl ?_
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · let ctx := [num 0, denial s, premise e s]
    let z : D true ctx (premise e s) := .weak _ (.weak _ .hyp)
    let prior : D true ctx (imp (num 0) (natAt 0)) :=
      lift (.done ⟨_,.old 0 (by decide) rfl⟩) _
    let g : D true ctx (imp (neg (plusTwoNeg e)) (lit s.body)) :=
      mp (mp (ui 0 (upperBody e s) rfl) z) (mp prior .hyp)
    let ns : D true ctx (neg (lit s.body)) :=
      mp (mp (selfInst 0 _) (.weak _ .hyp)) .hyp
    let p := mp (lift (dne _) ctx) (mt g ns)
    exact ded (mp (ui 1 _ rfl) p)

def finish (e s : Unary) :
    D true [] (imp (premise e s) (imp (two e) (goal s))) := by
  let z := all 0 (imp (ex 1 (nxt 1) (lit (succAt 1 0))) (neg (lit e.body)))
  have genH : ∀ a ∈ [denial s, premise e s], a.occurs 0 = false := by
    intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have genW : ∀ a ∈ [denial s, premise e s], a.occurs 1 = false := by
    intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp [denial, occurs, s.closed 1 (by decide)]
    · exact fresh_one e s
  let q : D true [denial s, premise e s] z :=
    gen 0 genH (unpack 1 genW (e.closed 1 (by decide))
      (ded (mp (ui 0 _ rfl) (mp (.weak _ (first e s)) .hyp))))
  let p : D true [premise e s] (imp (denial s) z) := ded q
  exact ded (ded (mt (.weak _ p) .hyp))

end Conditional

opaque condBlock (e s : Unary) :
    Block true (imp (all 0 (upperBody e s)) (imp (two e) (goal s))) :=
  (Conditional.finish e s).block

end LTF.B

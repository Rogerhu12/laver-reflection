import LTF.LA7.Inference

/-! The tag-5 rule at zero retains the entire list [c,d,p].
Inspect only the tag and the first field of the head. -/
namespace LTF.LA7
open Laver.Arith (Form Term Proof Context)
open LTF.A.Model
open LTF.B.Internal
open LTF.B.HeadCheck (valPair valNext nonzero)

private inductive Shape {n : Nat} : Term n → Term n → Prop where
  | other (j : Nat) (h : 5 ≠ j) (l z : Term n) : Shape l (pairT (.num j) z)
  | more (l i z : Term n) : Shape l (pairT (.num 5) (pairT (Laver.Arith.next i) z))
  | done (z : Term n) : Shape (pairT (.num 4) z) (pairT (.num 5) (pairT (.num 0) z))

private theorem catalogue (c : Clause) (hc : c ∈ I.Translate.program) :
    Shape c.lhs c.head := by
  rw [I.Translate.program, List.mem_append] at hc
  rcases hc with h | h
  · simp only [I.Translate.terms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact .other 3 (by decide) _ _
  · simp only [I.Translate.formulas, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .done _
    · exact .more _ _ _
    · exact .other 6 (by decide) _ _

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

private theorem Shape.left {l r : Term n} (h : Shape l r) (γ : Fin n → M) (z : M)
    (e : pair (num 5) (pair (num 0) z) = val γ r) : val γ l = pair (num 4) z := by
  cases h with
  | other j hj l y =>
    rw [valPair] at e
    have hne : (num 5 : M) ≠ num j :=
      sound (A.Outer.neNum (x := 5) (y := j) hj) (M := M) Fin.elim0
    exact (hne (pair_inj e).1).elim
  | more l i y =>
    rw [valPair, valPair, valNext] at e
    exact (succ_ne_zero _ (pair_inj (pair_inj e).2).1.symm).elim
  | done y =>
    rw [valPair, valPair] at e
    exact congrArg (pair (num 4)) (pair_inj (pair_inj e).2).2.symm

theorem zeroForced (z : M)
    (h : Forced I.Translate.program (pair (num 5) (pair (num 0) z))) :
    Forced I.Translate.program (pair (num 4) z) :=
  requiredLeft (nonzero _ _) (fun c hc γ => (catalogue c hc).left γ z) h

/-- Uniform PA inversion, including nonstandard payloads. -/
theorem zeroBlock (Γ : Context n) (c d p : Term n) :
    Proof Γ (.imp (Horn.prov I.Translate.program (nodeT 5 [.num 0,c,d,p]))
      (Horn.prov I.Translate.program (nodeT 4 [c,d,p]))) := by
  apply I.consequence
  intro K _ _ ρ _
  rw [sat, satProv, satProv]
  exact zeroForced (val ρ (listT [c,d,p]))

end LTF.LA7

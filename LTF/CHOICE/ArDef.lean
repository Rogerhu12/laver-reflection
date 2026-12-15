import LTF.CHOICE.ArAssignments
import LTF.RULES.Definable3
import LTF.A.DefTerm

/-! The comparison invariant is an arithmetic predicate, which permits
induction on the literal addresses of either translation tape. -/
namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop}

theorem naturalDef (w : World M X) : Definable (fun a => Arithmetic.Natural w.mem (w.read a)) := by
  let t := num 0 (M := M)
  have h (a : M) : Arithmetic.Natural w.mem (w.read a) ↔
      w.holds (B.FromTape.Translate.Graph.natZ t (S t)) (pair a t) := by
    have d : Reading.Saved w (pair a t) (S t) t (w.read a) :=
      ⟨lt_succ_self _,w.ofLookup (Assignment.first _ _)⟩
    exact Iff.symm (Reading.natural d)
  simp only [Definable,h]
  exact app₂ w.defined (dt_const _) (dt_pair (dt_var 0) (dt_const _))

private theorem evaluateDef (w : World M X) {n : Nat} (h i z p a : Fin n) :
    DP (fun e => Evaluates w (e h) (e i) (e z) (e p) (w.read (e a))) := by
  have eq (f z a : M) : w.value f z = w.read a ↔
      ∃ u, Diagonal.Lookup f z u ∧ w.read u = w.read a := by
    obtain ⟨u,l⟩ := Diagonal.existsLookup f z
    constructor
    · intro h
      exact ⟨u,l,(w.ofLookup l).symm.trans h⟩
    rintro ⟨y,k,e⟩
    exact (w.ofLookup k).trans e
  unfold Evaluates Fixed
  apply dp_all
  apply dp_imp
  · apply dp_all
    apply dp_imp
    · definable
    apply w.dpSame <;> apply dt_var
  apply dp_iff
  · apply app₂ w.defined <;> apply dt_var
  simp only [eq]
  apply dp_ex
  apply dp_and
  · apply Assignment.dpLookup <;> apply dt_var
  apply app₂ w.equality <;> apply dt_var

namespace Comparison
variable (C : Comparison w v s)

theorem linkedDef : Definable₂ (fun a b => C.Linked (w.read a) (v.read b)) := by
  unfold Definable₂ Linked
  exact dp_and (app₁ (naturalDef w) (dt_var 0))
    (dp_and (app₁ (naturalDef v) (dt_var 1)) C.equalDef)

private theorem valuesDef (C : Comparison w v s) :
    DP (n := 4) (fun e => C.Linked (w.value (e 0) (e 1)) (v.value (e 2) (e 3))) := by
  have h (a i b j : M) : C.Linked (w.value a i) (v.value b j) ↔
      ∃ x y, Diagonal.Lookup a i x ∧ Diagonal.Lookup b j y ∧ C.Linked (w.read x) (v.read y) := by
    constructor
    · intro g
      obtain ⟨x,hx⟩ := Diagonal.existsLookup a i
      obtain ⟨y,hy⟩ := Diagonal.existsLookup b j
      exact ⟨x,y,hx,hy,by rwa [← w.ofLookup hx,← v.ofLookup hy]⟩
    rintro ⟨x,y,hx,hy,k⟩
    rwa [w.ofLookup hx,v.ofLookup hy]
  simp only [h]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply Assignment.dpLookup <;> apply dt_var
  apply dp_and
  · apply Assignment.dpLookup <;> apply dt_var
  apply app₂ C.linkedDef <;> apply dt_var

theorem alignedDef : Definable₃ C.Aligned := by
  unfold Definable₃ Aligned
  apply dp_all
  apply dp_imp
  · definable
  apply app₄ (R := fun a i b j => C.Linked (w.value a i) (v.value b j)) (valuesDef C) <;>
    apply dt_var

theorem formulaDef : Definable₂ C.Formula := by
  unfold Definable₂ Formula
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₃ C.alignedDef <;> apply dt_var
  exact dp_iff (app₂ w.defined (dt_var 3) (dt_var 1)) (app₂ v.defined (dt_var 3) (dt_var 0))

theorem termDef : Definable₃ C.Term := by
  have h (i z u : M) : C.Term i z u ↔
      ∀ e f, C.Aligned i e f → ∃ a b, C.Linked (w.read a) (v.read b) ∧
        Evaluates w i e z u (w.read a) ∧ Evaluates v i f z u (v.read b) := by
    constructor
    · intro k e f d
      obtain ⟨x,y,t,g,l⟩ := k e f d
      refine ⟨w.quote x,v.quote y,?_⟩
      rw [w.read_quote,v.read_quote]
      exact ⟨t,g,l⟩
    intro k e f d
    obtain ⟨a,b,l⟩ := k e f d
    exact ⟨_,_,l⟩
  simp only [Definable₃,h]
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₃ C.alignedDef <;> apply dt_var
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ C.linkedDef <;> apply dt_var
  exact dp_and (evaluateDef w 4 3 5 6 1) (evaluateDef v 4 2 5 6 0)

end Comparison
end LTF.CHOICE

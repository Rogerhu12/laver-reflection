import LTF.A.SubInterpret
import LTF.B.FromTape.Recode

/-! The period branch always has exactly two witnesses. In particular
blocks with no prefix cannot be diverted to the fixed generator. For
the diagonal implication, choose the same implementation formula for
both occurrences and derive the conclusion on a fresh proof tape. -/
namespace LTF.B.FromTape
open LTF.A.Model
open LTF.I.Direct (independent)
open Laver.Arith (Proof Form)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {B c l f p u : M}

theorem arity_of_marked (h : Marked u) : ∃ y, u = pair (num 2) y := by
  obtain ⟨k,hk⟩ := (sat_ex ..).mp (show sat (ext u Fin.elim0)
    (.ex (A.Outer.instanceGraph A.Outer.fixed (A.Outer.single (.var 0)) (.var 1))) from h)
  obtain ⟨_,_,_,d,x,y,e,r,_⟩ := (sat_instanceGraph ..).mp hk
  have a : (num A.sigmaBlock.code : M) = pair d x := e
  rw [A.Block.code,num_pair] at a
  have b : num 2 = d := (pair_inj a).1
  exact ⟨y,by rw [b]; exact r⟩

theorem arity_PA :
    Proof (n := 5) [] (.imp (I.Translation.recognized (.var 1))
      (.ex (.eq (.var 2) (Internal.pairT (.num 2) (.var 0))))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,marked_iff,sat_ex]
  exact arity_of_marked

theorem unmarked_of_empty (e : u = pair (num 0) p) : ¬ Marked u := by
  intro h
  obtain ⟨y,hy⟩ := arity_of_marked h
  exact (by decide : (0 : Nat) ≠ 2) (num_inj.mp (pair_inj (e.symm.trans hy)).1)

theorem matrix_of_empty (ok : Translate.Checked B c l)
    (e : H.Seen B c l 2 [num 0,pair (num 0) p,f]) : H.Seen B c l 1 [num 0,p,f] := by
  obtain ⟨i,hi,di⟩ := e
  obtain ⟨q,hq,st⟩ := ok i hi
  rw [H.digit_unique hq di] at st
  obtain ⟨j,a,r,hj⟩ := st.block
  obtain ⟨rfl,rfl⟩ := pair_inj r
  rcases hj with ⟨_,hm⟩ | ⟨t,_,bad,_⟩
  · exact Source.earlier hi hm
  · exact (succ_ne_zero t bad.symm).elim

namespace Diagonal

private theorem pairEq {i j k n : M} : pair i j = pair k n ↔ i = k ∧ j = n :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

private theorem child (ok : Translate.Checked B c l)
    (e : H.Seen B c l 1 [num 0,A.Model.node 8 p p,f]) : Translate.Matrix (num 0) p := by
  obtain ⟨i,hi,di⟩ := e
  obtain ⟨q,hq,st⟩ := ok i hi
  rw [H.digit_unique hq di] at st
  rcases st.matrix with ⟨bad,_⟩|⟨a,b,g,k,row⟩
  · simp [A.Model.node,pairEq,num_inj] at bad
  rcases row with ⟨_,_,bad⟩|⟨ha,_,prop⟩|⟨_,_,bad⟩
  · simp [A.Model.node,pairEq,num_inj] at bad
  · rcases prop with ⟨e,_⟩|⟨bad,_⟩
    · have e₁ : p = a := (pair_inj (pair_inj e).2).1
      subst a
      exact Translate.matrix_exists ok (Source.earlier hi ha)
    · simp [A.Model.node,pairEq,num_inj] at bad
  · simp [A.Model.node,pairEq,num_inj] at bad

/-- A stored theorem need not be the most recent line. Copy it by MP
with its own identity proof to obtain the final-line certificate. -/
theorem conclude (wf : Formed p) (proved : Prov p) : ∃ d, Accepted d p := by
  obtain ⟨t,ht,hp,_⟩ := proved _ Scan.empty
  obtain ⟨v,hv,hid,keep⟩ := (Implies.refl wf).2.2 t ht
  obtain ⟨d,_,last⟩ := Scan.mp hv (WellFormed.fromForm wf) (keep _ hp) hid
  exact ⟨d,last⟩

def diagonal : Form 5 :=
  .ex (.eq (.var 2) (Internal.pairT (.num 0)
    (Internal.pairT (.num 8) (Internal.pairT (.var 0) (.var 0)))))

theorem convert (ρ : Fin 5 → M) (e : sat ρ diagonal)
    (tr : sat ρ independent.translate) : sat ρ result := by
  rw [diagonal,sat_ex] at e
  obtain ⟨t,h⟩ := e
  have eq : ρ 1 = pair (num 0) (A.Model.node 8 t t) := h
  obtain ⟨B,c,l,ok,root⟩ := Translate.read ρ tr
  rw [eq] at root
  obtain ⟨v,w,d⟩ := child ok (matrix_of_empty ok root)
  obtain ⟨a,ha⟩ := conclude (Syntax.imp w w) (Implies.refl w).2.2
  have target : Ordinary (ρ 1) (Source.impS v v) := by
    rw [eq]
    exact Translate.empty_row (Translate.implication_row d d)
  exact ordinary_intro (unmarked_of_empty eq) target ha

/-- The input matrix may have arbitrary internally coded bounded
quantifiers and arithmetic operations. No proof assumption is needed. -/
theorem diagonal_PA : Proof [] (.imp diagonal (.imp independent.translate result)) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro e
  rw [sat]
  exact convert ρ e

#check arity_PA
#print axioms arity_PA
#check diagonal_PA
#print axioms diagonal_PA

end Diagonal
end LTF.B.FromTape

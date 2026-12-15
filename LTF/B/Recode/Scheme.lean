import LTF.B.Recode.Numerals
import LTF.B.Recode.Zero

/-! Convert one fixed scheme certificate by reusing its input index,
constructing the independent numeral rows and appending the actual
scheme rule followed by MP. -/
namespace LTF.B.Recode
open LTF.A.Model
open Laver.Arith (Term)
open Internal
variable {M : Type} [Ops M]

open LaverReflection in
/-- The equation in theoremRow under q,m,p, at the original depth. -/
def SchemeEquation (p q : M) :=
  ∀ ρ : Fin 13 → M, ρ 0 = p → ρ 2 = q →
    sat ρ (eqn (LaverReflection.slot 10)
      (exS (N 0) (andS (LaverReflection.slot 12) (LaverReflection.embedding (N 0) (N 1)))) 13)

variable [IsPA M]

theorem readyScheme {P : M → Prop} {m p q h : M}
    (numOk : P (nmRow m (num 0) p)) (formed : P (well q h))
    (eqn : SchemeEquation p q) : Ready P (line q) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨j,hj,dj⟩ := move _ numOk
    obtain ⟨w,hw,dw⟩ := move _ formed
    unfold checkRow
    intro _ _ _ _ _
    refine supply q ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply h ?_
      refine supply w ?_
      refine combine hw ?_
      writeCertifiedDigit dw
    · intro _ _ skip
      apply False.elim
      apply skip
      refine supply m ?_
      refine supply p ?_
      refine combine ?_ ?_
      · refine supply j ?_
        refine combine hj ?_
        writeCertifiedDigit dj
      · exact eqn _ rfl rfl
  · intro a b k e
    have bad : (5 : Nat) = 0 := (A.Model.node_inj (i := 5) (j := 0) e).1
    cases bad

/-- The implication tape already contains both necessary formations.
The proof of the independent axiom is produced here, never assumed. -/
theorem applyScheme {m a b v q : M} (digits : NumeralPair m a b)
    (eqn : SchemeEquation a v) (link : Built (arrow v q)) : Built q := by
  intro bound
  obtain ⟨B,c,l,nums,na,_⟩ := digits
  obtain ⟨K,n,t,_,_,⟨i,hi,_,di⟩,rows,h,high,w,hw,dw⟩ := link bound
  obtain ⟨r,dr,ok⟩ := rows w hw
  obtain ⟨⟨u,hu,du⟩,⟨j,hj,dj⟩⟩ := ok.2 v q h (dr.unique dw)
  have left : Seen K t n (well v h) := ⟨u,lt_trans hu hw,du⟩
  have right : Seen K t n (well q h) := ⟨j,lt_trans hj hw,dj⟩
  have use : Ready (fun x => Seen K t n x ∨ Seen B c l x) (line v) :=
    readyScheme (m := m) (h := h) (.inr na) (.inl left) eqn
  obtain ⟨C,s,_,_,dv,valid,keep⟩ := joinRows (R := Ready) readyMono rows nums use
  let k := add n l
  have proved : Seen C s (S k) (line v) := ⟨k,lt_succ_self k,dv⟩
  have imp : Seen C s (S k) (line (arrow v q)) := keep _ (.inl ⟨i,hi,di⟩)
  have wf : Seen C s (S k) (well q h) := keep _ (.inl right)
  obtain ⟨D,z,big,small,out,finalRows,move⟩ := appendRow valid (readyMP proved imp wf)
  exact ⟨D,S (S k),z,big,small,⟨S k,lt_succ_self _,rfl,out⟩,finalRows,h,high,move _ wf⟩

/-- An implication between the two encodings of the same axiom.
No source proof or target proof of that axiom is part of this input. -/
def SchemeLink (D : Type) [Ops D] :=
  ∀ {n} (ρ : Fin n → D) (k a b : Term n),
    sat ρ (Horn.prov numeralRules (ticket k a b)) →
    ∀ u w, NumeralPair (val ρ k) u w →
      ∃ v, SchemeEquation u v ∧ Built (arrow v (val ρ (packT 0 a (.num embedding.body.code))))

theorem schemeRows (link : SchemeLink M) : SchemeRows M := by
  intro n ρ k a b tick
  obtain ⟨u,w,digits⟩ := numerals (val ρ k)
  obtain ⟨v,hv,imp⟩ := link ρ k a b tick u w digits
  exact applyScheme digits hv imp

theorem icOfLinks
    (origin : ∀ (D : Type) [Ops D] [IsPA D], OriginRows D)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeLink D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D)
    (special : SpecialRows) (program : ProgramRows) :
    I.Direct.Recode I.Direct.implementation I.Direct.independent :=
  icOfAxioms origin (fun D _ _ => schemeRows (scheme D)) logical special program

#print axioms applyScheme
#print axioms icOfLinks
end LTF.B.Recode

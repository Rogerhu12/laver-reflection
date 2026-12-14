import LTF.B.Recode.Scheme
import LTF.B.FromTape.Source

/-! Read the same independent row certificates after changing the tape
base. This is a bridge between B3's construction invariant and B4's
literal reader; neither proof predicate is replaced. -/
namespace LTF.EXPORT.SchemeReader
open LTF.A.Model
open LTF.B.Recode
open scoped LTF.B.Recode
open LTF.I.Direct (independent)
open LTF.B.FromTape

variable {M : Type} [Ops M] [IsPA M]
variable {B c l q : M}

/-- Turn a checked row block with its actual last line into the literal
independent proof predicate, retaining its base, length and digits. -/
theorem proofFromRows (big : lt (num 1) B) (small : lt c (pow B l))
    (last : ∃ i, lt i l ∧ S i = l ∧ Dig B c i (line q))
    (rows : ValidRows Ready B c l) (u a b : M) :
    sat (row q u (pair B (pair l c)) a b) independent.proof := by
  obtain ⟨i,hi,hl,d⟩ := last
  let ρ := row q u (pair B (pair l c)) a b
  change sat ρ (LaverReflection.prfTE (LaverReflection.slot 2) (LaverReflection.slot 4) 5)
  refine supply B ?_
  refine supply l ?_
  refine supply c ?_
  refine combine rfl ?_
  refine combine big ?_
  refine combine small ?_
  refine combine ?_ ?_
  · refine supply i ?_
    refine combine hi ?_
    refine combine hl ?_
    writeCertifiedDigit d
  · intro j hj
    obtain ⟨r,dr,ready⟩ := rows j hj
    refine supply r ?_
    refine combine dr.1 ?_
    refine combine ?_ ?_
    · writeCertifiedDigit dr
    · exact ready.1 ρ B l c j (fun _ h => h)

/-- The header is injective, so the operational rows read by Source
belong to this same B,c,l, not just to an existentially related tape. -/
theorem checkedFromRows (big : lt (num 1) B) (small : lt c (pow B l))
    (last : ∃ i, lt i l ∧ S i = l ∧ Dig B c i (line q))
    (rows : ValidRows Ready B c l) : Source.Checked B c l := by
  let ρ := row q (num 0) (pair B (pair l c)) (num 0) (num 0)
  have raw : sat ρ independent.proof :=
    proofFromRows big small last rows _ _ _
  obtain ⟨K,n,t,eq,_,_,_,checked⟩ := (Source.proof_iff ρ).mp raw
  change pair B (pair l c) = pair K (pair n t) at eq
  have baseEq := (pair_inj eq).1
  have tailEq := (pair_inj eq).2
  have lenEq := (pair_inj tailEq).1
  have codeEq := (pair_inj tailEq).2
  rw [← baseEq,← lenEq,← codeEq] at checked
  exact checked

/-- Append a theorem block to the two numeral certificates and repeat
its final rule. The extra theorem is used only to read the complete tape.
Both numeral rows, with the original internal m, survive unchanged. -/
theorem numeralRows {m a b z : M} (p : NumeralPair m a b) (seed : Built z) :
    ∃ K t n, Source.Checked K t n ∧
      LTF.H.Seen K t n 4 [m,num 0,a] ∧
      LTF.H.Seen K t n 4 [m,num 1,b] := by
  obtain ⟨B,c,l,rows,left,right⟩ := p
  obtain ⟨C,n,d,_,_,⟨j,hj,_,dj⟩,tail,_⟩ := seed (num 0)
  obtain ⟨r,dr,ready⟩ := tail j hj
  have eq : r = line z := dr.unique dj
  rw [eq] at ready
  have step : Ready (fun x => Seen B c l x ∨ Seen C d n x) (line z) :=
    readyMono (fun _ h => by
      obtain ⟨i,hi,di⟩ := h
      exact Or.inr ⟨i,lt_trans hi hj,di⟩) ready
  obtain ⟨K,t,big,small,last,final,keep⟩ :=
    joinRows (R := Ready) readyMono rows tail step
  have checked : Source.Checked K t (S (add l n)) :=
    checkedFromRows big small ⟨add l n,lt_succ_self _,rfl,last⟩ final
  refine ⟨K,t,S (add l n),checked,?_,?_⟩
  · obtain ⟨i,hi,di⟩ := keep _ (Or.inl left)
    exact ⟨i,hi,Dig.spec.mp di⟩
  · obtain ⟨i,hi,di⟩ := keep _ (Or.inl right)
    exact ⟨i,hi,Dig.spec.mp di⟩

#check checkedFromRows
#check numeralRows
#print axioms checkedFromRows
#print axioms numeralRows

end LTF.EXPORT.SchemeReader

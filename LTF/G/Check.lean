import LTF.G.RawSyntax
import LTF.G.Interpret
import LTF.G.Bottom
import LTF.G.Instance
import LTF.G.PA

namespace LTF.G
variable {α σ : Type} (B : Arena α σ) (D : B.Language) (n : Nat)

/-- Check the type used by the adjacent-level proofs. -/
theorem exactRange :
    ∃ Y, (B.adjacent D n).RangeSet Y ∧ Closed (B.level D (n+1)).mem Y := by
  obtain ⟨t,ht,_,eq,cl,_⟩ := B.representLevel D n
  exact ⟨(B.level D (n+1)).cls t ht,eq,cl⟩

/-- Changing both representatives independently preserves the reading. -/
example (v w t u : B.Tag (n+1))
    (hv : W (B.rel (n+1)) v) (hw : W (B.rel (n+1)) w)
    (ht : W (B.rel (n+1)) t) (hu : W (B.rel (n+1)) u)
    (a : Sim (B.rel (n+1)) v w) (b : Sim (B.rel (n+1)) t u) :
    let M := B.level D (n+1)
    M.mem (M.cls v hv) (M.cls t ht) ↔ M.mem (M.cls w hw) (M.cls u hu) :=
  Adj.change_reps (M := B.level D (n+1)) hv hw ht hu a b

/-- The quotient map is injective and reflects membership. -/
example (x y : (B.level D n).World) :
    let A := B.adjacent D n
    ((A.inc x = A.inc y) ↔ x = y) ∧
    ((B.level D (n+1)).mem (A.inc x) (A.inc y) ↔ (B.level D n).mem x y) := by
  let A := B.adjacent D n
  exact ⟨⟨fun e => A.toLift.inj e,congrArg A.inc⟩,A.mem_iff x y⟩

#check Arena.fromRecords
#print axioms Arena.fromRecords
#check Arena.representLevel
#check exactRange
#check Arena.bottomRow
#check Level.interpret_ok
#check Derivation.schemaTransferPA
#check instanceAtTop
#print axioms Arena.representLevel
#print axioms exactRange
#print axioms Arena.bottomRow
#print axioms Level.interpret_ok
#print axioms Derivation.schemaTransferPA
#print axioms instanceAtTop

end LTF.G

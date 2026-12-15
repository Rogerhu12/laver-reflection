import LTF.CHOICE.TapeInput
import LTF.DESCENT.AssignmentLayout
import LTF.DESCENT.Logical
import LTF.RULES.NormShape

/-! An internal proof can use an arbitrary additional axiom set. It
does not have to be definable. Induction uses only semantic properties
of the six kinds of tape rows. -/
namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {A : M → Prop} {R : H.Prior M} {k : w.NumberOps}

def Formed (p h : M) := WF p ∧ ∀ i, le h i → Absent i p

def Replaces (w : World M X) (p x y q : M) :=
  WF p → ∀ e f, w.Replaced x y e f → (w.holds q e ↔ w.holds p f)

def NumberAt (w : World M X) (m x p : M) :=
  lt x (num 2) ∧ ∀ e, w.SlotNumber e x m → w.holds p e

structure Axioms (w : World M X) (A : M → Prop) : Prop where
  fixed : ∀ q, Source.Fixed q → w.Valid q
  separation : ∀ h p, Formed p h → w.Valid (Source.separation h p)
  replacement : ∀ h p, Formed p h → w.Valid (Source.replacement h p)
  extra : ∀ q, A q → w.Valid q

def Instances (w : World M X) (k : w.NumberOps) (d : M) :=
  ∀ m, le m d → ∀ e, w.holds Source.embeddingCode (w.put e (num 0) (k.number m))

structure Facts (w : World M X) (R : H.Prior M) : Prop where
  formed : ∀ p h, R 0 [p,h] → Formed p h
  absent : ∀ p x, R 1 [p,x] → Absent x p
  replaces : ∀ p x y q, R 2 [p,x,y,q] → Replaces w p x y q
  closed : ∀ p h q, R 3 [p,h,q] → w.Valid p → w.Valid q
  number : ∀ m x p, R 4 [m,x,p] → NumberAt w m x p
  valid : ∀ q, R 5 [q] → w.Valid q

theorem formedDef : Definable₂ (Formed (M := M)) := by
  unfold Definable₂ Formed
  apply dp_and
  · exact app₁ RULES.NormImages.wfDefined (dt_var 0)
  apply dp_all
  apply dp_imp
  · unfold le
    definable
  unfold Absent
  exact app₂ (RULES.RawRec.runDef B.Raw.free)
    (dt_pair (dt_var 0) (dt_var 1)) (dt_const (num 0))

theorem absentDef : Definable₂ (Absent (M := M)) := by
  unfold Definable₂ Absent
  exact app₂ (RULES.RawRec.runDef B.Raw.free)
    (dt_pair (dt_var 0) (dt_var 1)) (dt_const (num 0))

theorem replacesDef (w : World M X) : Definable₄ (Replaces w) := by
  unfold Definable₄ Replaces
  apply dp_imp
  · exact app₁ RULES.NormImages.wfDefined (dt_var 0)
  apply dp_all
  apply dp_all
  apply dp_imp
  · unfold World.Replaced
    apply dp_and
    · apply w.dpSame <;> apply dt_var
    apply dp_all
    apply dp_imp
    · unfold Ne
      definable
    apply w.dpSame <;> apply dt_var
  apply dp_iff <;> apply app₂ w.defined <;> apply dt_var

theorem numberAtDef (w : World M X) :
    Definable₄ (fun m x p (_ : M) => NumberAt w m x p) := by
  unfold Definable₄ NumberAt
  apply dp_and
  · exact dp_lt (dt_var 1) (dt_const (num 2))
  apply dp_all
  exact dp_imp (app₄ w.slotNumberDef (dt_var 0) (dt_var 2) (dt_var 1) (dt_const (num 0)))
    (app₂ w.defined (dt_var 3) (dt_var 0))

private theorem unpack (w : World M X) (R : H.Prior M) :
    Facts w R ↔
    (∀ p h, R 0 [p,h] → Formed p h) ∧
    (∀ p x, R 1 [p,x] → Absent x p) ∧
    (∀ p x y q, R 2 [p,x,y,q] → Replaces w p x y q) ∧
    (∀ p h q, R 3 [p,h,q] → w.Valid p → w.Valid q) ∧
    (∀ m x p, R 4 [m,x,p] → NumberAt w m x p) ∧
    (∀ q, R 5 [q] → w.Valid q) := by
  constructor
  · exact fun f => ⟨f.formed,f.absent,f.replaces,f.closed,f.number,f.valid⟩
  rintro ⟨a,b,c,d,e,f⟩
  exact ⟨a,b,c,d,e,f⟩

theorem factsDef (w : World M X) (B c l : M) :
    Definable (fun j => le j l → Facts w (H.Seen B c j)) := by
  unfold Definable
  simp only [unpack,H.Seen,H.pack,List.foldr_cons,List.foldr_nil]
  apply dp_imp
  · unfold le
    definable
  have numbers {m x p : (Fin 4 → M) → M} (a : DT m) (b : DT x) (e : DT p) :
      DP (fun ρ => NumberAt w (m ρ) (x ρ) (p ρ)) :=
    app₄ (numberAtDef w) a b e (dt_const (num 0))
  repeat' first
    | apply app₂ (H.digit_def B c)
    | apply app₂ formedDef
    | apply app₂ absentDef
    | apply app₄ (replacesDef w)
    | apply numbers
    | apply app₁ w.defValid
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

#print axioms factsDef
end LTF.CHOICE.Tape

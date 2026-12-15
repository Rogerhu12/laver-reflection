import LTF.CHOICE.TapeGeneral
import LTF.EXPORT.LogicalZFCore
import LTF.DESCENT.Image

/-! Produce both independent scheme proofs at the actual internal
span, closing and then reopening all the names in the PA model. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.B.FromTape.Source (separation replacement)
open LTF.EXPORT.SchemeLogic
open LTF.DESCENT
variable {n : M}

theorem matrixCert (w : WF p) (b : Span.Bound p n) : Certificate (well p n) := by
  let P := fun a : M => ∀ m h : M, Span.Bound a m → le m h → Certificate (well a h)
  have d : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp (app₂ (RULES.RawRec.runDef B.Raw.span) (dt_var 2) (dt_var 1))
    apply dp_imp
    · unfold le
      definable
    unfold well A.Model.node
    apply app₁ certificateDefinable
    repeat' first | apply dt_pair | apply dt_const | apply dt_var
  suffices P p from this n n b (le_refl n)
  apply onFormula _ d _ _ _ _ _ w
  · intro i j m h k l
    obtain ⟨a,b⟩ := Span.variables (.inl rfl) k
    exact Certificate.start (readyAtom (.inl rfl) (lt_of_lt_of_le a l) (lt_of_lt_of_le b l))
  · intro i j m h k l
    obtain ⟨a,b⟩ := Span.variables (.inr rfl) k
    exact Certificate.start (readyAtom (.inr rfl) (lt_of_lt_of_le a l) (lt_of_lt_of_le b l))
  · intro i _ ih m h k l
    exact (ih m h (Span.negative k) l).one (fun _ u => readyNot u)
  · intro i j _ _ ih jh m h k l
    obtain ⟨u,v,f,g,r,s⟩ := Span.implication k
    exact (ih u h f (le_trans r l)).two (jh v h g (le_trans s l)) (fun _ a b => readyArrow a b)
  intro i j _ ih m h k l
  obtain ⟨r,v,g,s⟩ := Span.binder k
  exact (ih v h g (le_trans s l)).one (fun _ a => readyQuant (lt_of_lt_of_le r l) a)

theorem closure (w : WF p) (n : M) :
    ∃ q, Certificate (closureRow p n q) ∧ WF q ∧ Implies q p := by
  let P := fun i => ∃ q, Certificate (closureRow p i q) ∧ WF q ∧ Implies q p
  have d : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_and
    · unfold closureRow B.HeadCheck.three
      apply app₁ certificateDefinable
      repeat' first | apply dt_pair | apply dt_const | apply dt_var
    exact dp_and (app₁ RULES.NormImages.wfDefined (dt_var 0))
      (app₂ impliesDefinable (dt_var 0) (dt_const p))
  apply induction_on n d
  · exact ⟨p,Certificate.start (readyClosureZero _),w,Implies.refl (formed w)⟩
  rintro i ⟨q,cert,h,l⟩
  have back : Implies (universal i q) q :=
    ⟨Formed.all i (formed h),formed h,builtSelfInst i (formed h) (self h)⟩
  exact ⟨universal i q,cert.one (fun _ a => readyClosureStep a),wfAllIntro i h,back.trans l⟩

theorem replacementEq (n p : M) : replacement n p = Code.replacement n p := by
  have aux : Code.auxiliary n = S (S (add n (num 2))) := by
    unfold Code.auxiliary
    rw [numeral 3,add_succ,numeral 2,add_succ]
  unfold Code.replacement Code.uniqueOutput
  rw [aux]
  rfl

theorem sepBuilt (w : WF p) (b : Span.Bound p n) : Built (Code.separation n p) := by
  obtain ⟨q,c,v,l⟩ := closure (Code.wfSep n w) n
  have h : Built q := buildWithTwo (formed v) (matrixCert w b) c
    (fun _ _ wf matrix closed => readySeparation matrix closed wf)
  exact builtMP l.2.2 h

theorem replBuilt (w : WF p) (b : Span.Bound p n) : Built (Code.replacement n p) := by
  obtain ⟨q,c,v,l⟩ := closure (Code.wfRepl n w) n
  rw [← replacementEq] at c
  have h : Built q := buildWithTwo (formed v) (matrixCert w b) c
    (fun _ _ wf matrix closed => readyReplacement matrix closed wf)
  exact builtMP l.2.2 h

variable {s : M} (hs : Consistent s)

theorem slices (w : WF p) (e : M) :
    G.Slice (table hs).raw.mem ((table hs).raw.test p e) := by
  obtain ⟨n,b⟩ := RULES.RawRun.total B.Raw.span p
  exact ((table hs).raw.separationAt w b e).mp (valid hs (Code.wfSep n w) (sepBuilt w b) e)

theorem images (w : WF p) (e : M) (a : (table hs).Domain) :
    G.FunctionalOn (table hs).raw.mem ((table hs).raw.binary p e) a →
      G.Row (table hs).raw.mem (G.ImageOf (table hs).raw.mem ((table hs).raw.binary p e) a) := by
  obtain ⟨n,b⟩ := RULES.RawRun.total B.Raw.span p
  exact ((table hs).raw.replacementAt w b e).mp
    (valid hs (Code.wfRepl n w) (replBuilt w b) e) a

#print axioms slices
#print axioms images
end LTF.CHOICE.Henkin

import LTF.RULES.OnePointLogic
import LTF.B.RawZF

/-! The one-point interpretation validates the actual internal separation
and replacement programs and their full internal closure loops. The
three fixed literals which fail are kept explicit. This is not a proof
that the interpretation validates ZF. -/
namespace LTF.RULES.OnePoint
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode
open RawTree RawAccess
open LTF.H6.Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M]

def Standard : B.Fm → Prop
  | .eq _ _ => True
  | .mem _ _ => False
  | .neg a => ¬ Standard a
  | .imp a b => Standard a → Standard b
  | .all _ a => Standard a

private theorem binaryCode (k i j : Nat) :
    (num (B.node k [i,j]) : M) = atom k (num i) (num j) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

private theorem negativeCode (a : Nat) :
    (num (B.node 2 [a]) : M) = Choice.negCode (num a) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

/-- The external induction here is used only to read a specified fixed
template. The internal logical/substitution theorems are in OnePoint. -/
theorem standard (a : B.Fm) : Holds (num a.code : M) ↔ Standard a := by
  induction a with
  | eq i j =>
    rw [B.Fm.code,binaryCode]
    exact ⟨fun _ => True.intro,fun _ => equality _ _⟩
  | mem i j =>
    rw [B.Fm.code,binaryCode]
    exact ⟨fun h => notMembership _ _ h,False.elim⟩
  | neg a ih =>
    rw [B.Fm.code,negativeCode,negative]
    exact not_congr ih
  | imp a b ih jh =>
    rw [B.Fm.code,binaryCode,implication,ih,jh]
    rfl
  | all i a ih =>
    rw [B.Fm.code,binaryCode,universal,ih]
    rfl

theorem extensional : Holds (num B.ZAx.ext.form.code : M) := by
  apply (standard _).mpr
  simp [B.ZAx.form,Standard]

theorem empty : Holds (num B.ZAx.empty.form.code : M) := by
  apply (standard _).mpr
  simp [B.ZAx.form,B.emptyAt,B.ZFHelpers.exF,Standard]

theorem union : Holds (num B.ZAx.union.form.code : M) := by
  apply (standard _).mpr
  simp [B.ZAx.form,B.ZFHelpers.exF,B.ZFHelpers.iffF,B.ZFHelpers.andF,Standard]

theorem foundation : Holds (num B.ZAx.foundation.form.code : M) := by
  apply (standard _).mpr
  simp [B.ZAx.form,B.emptyAt,B.ZFHelpers.exF,B.ZFHelpers.andF,Standard]

/-- A uniform program-level assertion: operands and outputs remain
arbitrary elements of the PA model. -/
def Recognizes (program : B.Raw.A) (input : M) (P : Prop) :=
  ∀ output, Runs program input output → (Holds output ↔ P)

theorem Recognizes.congr {program : B.Raw.A} {input : M} {P Q : Prop}
    (h : Recognizes program input P) (eq : P ↔ Q) : Recognizes program input Q :=
  fun output run => (h output run).trans eq

theorem recognizeId (input : M) : Recognizes B.Raw.A.id input (Holds input) := by
  intro output run
  rw [runId run]

theorem recognizeEq (a b : B.Raw.A) (input : M) :
    Recognizes (eqA a b) input True := by
  intro output run
  obtain ⟨i,j,_,_,rfl⟩ := twoRead 0 run
  exact ⟨fun _ => True.intro,fun _ => equality i j⟩

theorem recognizeMem (a b : B.Raw.A) (input : M) :
    Recognizes (memA a b) input False := by
  intro output run
  obtain ⟨i,j,_,_,rfl⟩ := twoRead 1 run
  exact ⟨fun h => notMembership i j h,False.elim⟩

theorem recognizeNeg {a : B.Raw.A} {input : M} {P : Prop}
    (h : Recognizes a input P) : Recognizes (negA a) input (¬ P) := by
  intro output run
  obtain ⟨value,read,rfl⟩ := oneRead 2 run
  exact (negative value).trans (not_congr (h value read))

theorem recognizeImp {a b : B.Raw.A} {input : M} {P Q : Prop}
    (h : Recognizes a input P) (g : Recognizes b input Q) :
    Recognizes (impA a b) input (P → Q) := by
  intro output run
  obtain ⟨left,right,hl,hr,rfl⟩ := twoRead 3 run
  rw [implication,h left hl,g right hr]

theorem recognizeAll (name : B.Raw.A) {a : B.Raw.A} {input : M} {P : Prop}
    (h : Recognizes a input P) : Recognizes (allA name a) input P := by
  intro output run
  obtain ⟨i,value,_,read,rfl⟩ := twoRead 4 run
  exact (universal i value).trans (h value read)

theorem recognizeEx (name : B.Raw.A) {a : B.Raw.A} {input : M} {P : Prop}
    (h : Recognizes a input P) : Recognizes (exA name a) input P := by
  classical
  exact (recognizeNeg (recognizeAll name (recognizeNeg h))).congr
    ⟨fun double => Classical.byContradiction double,fun yes no => no yes⟩

theorem recognizeAnd {a b : B.Raw.A} {input : M} {P Q : Prop}
    (h : Recognizes a input P) (g : Recognizes b input Q) :
    Recognizes (andA a b) input (P ∧ Q) := by
  classical
  apply (recognizeNeg (recognizeImp h (recognizeNeg g))).congr
  constructor
  · intro denied
    constructor
    · apply Classical.byContradiction
      intro no
      exact denied (fun yes => (no yes).elim)
    · apply Classical.byContradiction
      intro no
      exact denied (fun _ => no)
  · rintro ⟨yesP,yesQ⟩ denied
    exact denied yesP yesQ

theorem recognizeIff {a b : B.Raw.A} {input : M} {P Q : Prop}
    (h : Recognizes a input P) (g : Recognizes b input Q) :
    Recognizes (iffA a b) input (P ↔ Q) :=
  (recognizeAnd (recognizeImp h g) (recognizeImp g h)).congr
    ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.mp,a.mpr⟩⟩

theorem separationBody (input : M) : Recognizes sepA input True := by
  unfold sepA
  apply recognizeAll
  apply recognizeEx
  apply recognizeAll
  apply (recognizeIff (recognizeMem _ _ input)
    (recognizeAnd (recognizeMem _ _ input) (recognizeId input))).congr
  simp only [false_and,iff_self]

theorem replacementBody (input : M) : Recognizes replA input True := by
  unfold replA
  apply recognizeAll
  have left : Recognizes (allA (.lit 0)
      (impA (memA (.lit 0) (B.Raw.span.add (.lit 2))) uniqA)) input True := by
    apply recognizeAll
    obtain ⟨value,read⟩ := RawRun.total uniqA input
    have recognized : Recognizes uniqA input (Holds value) := by
      intro other run
      rw [RawRun.unique run read]
    apply (recognizeImp (recognizeMem _ _ input) recognized).congr
    exact ⟨fun _ => True.intro,fun _ => False.elim⟩
  have right : Recognizes
      (exA ((B.Raw.span.add (.lit 2)).add (.lit 1))
        (allA (.lit 1) (iffA
          (memA (.lit 1) ((B.Raw.span.add (.lit 2)).add (.lit 1)))
          (exA (.lit 0) (andA (memA (.lit 0) (B.Raw.span.add (.lit 2))) B.Raw.A.id)))))
      input True := by
    apply recognizeEx
    apply recognizeAll
    apply (recognizeIff (recognizeMem _ _ input)
      (recognizeEx (.lit 0)
        (recognizeAnd (recognizeMem _ _ input) (recognizeId input)))).congr
    simp only [false_and,iff_self]
  apply (recognizeImp left right).congr
  exact ⟨fun _ => True.intro,fun _ _ => True.intro⟩

private theorem bindStepPreserves {input index old output : M}
    (run : Runs bindStep (pair input (pair index old)) output) :
    Holds output ↔ Holds old := by
  let env := pair input (pair index old)
  have root : Runs B.Raw.A.id env env := rfl
  have ri := head (tail root)
  have rv := tail (tail root)
  obtain ⟨value,read⟩ := RawRun.total
    (B.Raw.free.comp (B.Raw.A.pair B.Raw.A.id.tl.hd B.Raw.A.id.hd)) env
  rcases branch read (show Runs (.lit 1) env (num 1) from rfl) run with
    ⟨_,out⟩ | ⟨_,out⟩
  · obtain ⟨i,v,hi,hv,eq⟩ := twoRead 4 out
    rw [eq,RawRun.unique hi ri,RawRun.unique hv rv,universal]
  · rw [RawRun.unique out rv]

/-- The closure counter can be nonstandard. The proof follows the actual
internal primitive-recursion history and never unfolds a standard loop. -/
theorem closing {input output : M} (run : Runs closeA input output) :
    Holds output ↔ Holds input := by
  obtain ⟨start,hs,index,_,rec⟩ :=
    (RawRec.runPrim B.Raw.A.id B.Raw.span bindStep input output).mp run
  rw [runId hs] at rec
  let relation := Runs (M := M) bindStep
  have totalR : RawRec.Total relation := RawRun.total bindStep
  have single : RawRec.Functional relation := fun _ _ _ h g => RawRun.unique h g
  obtain ⟨history,rows,full⟩ := RawRec.history
    (RawRec.runDef bindStep) totalR input input (S index)
  have complete : RawRec.History relation input input (S index) history := ⟨rows,full⟩
  have hit := rec history (complete.closed single)
  let P := fun i => ∀ value, mark history i value → (Holds value ↔ Holds input)
  have defined : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · exact dp_mark (dt_const history) (dt_var 1) (dt_var 0)
    · exact dp_iff (app₁ holdsDefined (dt_var 0)) (app₁ holdsDefined (dt_const input))
  have all : P index := by
    apply induction_on index defined
    · intro value hit
      rw [rows.zero hit]
    · intro i ih value hit
      obtain ⟨prior,old,step⟩ := rows.next hit
      exact (bindStepPreserves step).trans (ih prior old)
  exact all output hit

theorem schemeTruth {tag : Nat} {body : B.Raw.A} {origin output : M}
    (valid : ∀ input : M, Recognizes body input True)
    (run : Runs (scheme tag body) (pair origin output) (num 1)) : Holds output := by
  let source := B.Raw.A.tag tag [B.Raw.ZACode.matrix]
  let result := closeA.comp (body.comp B.Raw.ZACode.matrix)
  have split := runBoth (a := B.Raw.wf.comp B.Raw.ZACode.matrix)
    (b := B.Raw.TapeAux.eqT B.Raw.A.id (source.pair result)) run
  obtain ⟨whole,read,eq⟩ := runEq split.2
  rw [runId read] at eq
  obtain ⟨sourceValue,resultValue,_,resultRead,out⟩ := runPair eq
  obtain ⟨bodyValue,bodyRead,closeRead⟩ := runComp resultRead
  obtain ⟨input,_,bodyRun⟩ := runComp bodyRead
  rw [(pair_inj out).2]
  exact (closing closeRead).mpr ((valid input bodyValue bodyRun).mpr True.intro)

theorem fixedOutput (z : B.ZAx) {origin output : M}
    (run : Runs (fixed z) (pair origin output) (num 1)) :
    output = num z.form.code := by
  obtain ⟨whole,read,literal⟩ :=
    runEq (a := B.Raw.A.id) (b := .lit (B.cons z.code z.form.code)) run
  have eq := (runId read).symm.trans (runLit literal)
  rw [numCons] at eq
  exact (pair_inj eq).2

/-- Precisely the three invalid fixed axioms remain as alternatives.
The two schemes use the actual generated code and closure certificate. -/
theorem rawZF {origin output : M}
    (run : Runs B.Raw.zf (pair origin output) (num 1)) :
    Holds output ∨ output = num B.ZAx.pair.form.code ∨
      output = num B.ZAx.power.form.code ∨ output = num B.ZAx.infinity.form.code := by
  rcases runEither (a := fixed .ext) run with fixedCase | run
  · rw [fixedOutput .ext fixedCase]
    exact .inl extensional
  rcases runEither (a := fixed .empty) run with fixedCase | run
  · rw [fixedOutput .empty fixedCase]
    exact .inl empty
  rcases runEither (a := fixed .pair) run with fixedCase | run
  · exact .inr (.inl (fixedOutput .pair fixedCase))
  rcases runEither (a := fixed .union) run with fixedCase | run
  · rw [fixedOutput .union fixedCase]
    exact .inl union
  rcases runEither (a := fixed .power) run with fixedCase | run
  · exact .inr (.inr (.inl (fixedOutput .power fixedCase)))
  rcases runEither (a := fixed .infinity) run with fixedCase | run
  · exact .inr (.inr (.inr (fixedOutput .infinity fixedCase)))
  rcases runEither (a := fixed .foundation) run with fixedCase | run
  · rw [fixedOutput .foundation fixedCase]
    exact .inl foundation
  rcases runEither (a := scheme 7 sepA) run with sep | repl
  · exact .inl (schemeTruth separationBody sep)
  · exact .inl (schemeTruth replacementBody repl)

#print axioms standard
#print axioms separationBody
#print axioms replacementBody
#print axioms closing
#print axioms rawZF
end LTF.RULES.OnePoint

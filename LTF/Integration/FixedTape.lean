import LTF.B.Target
import LTF.C.NoCycles
import LTF.C.Atom
import LTF.C.RankStep
import LTF.C.ChainTail
import LTF.C.Cut
import LTF.C.Squares
import LTF.C.Reduction
import LTF.C.LocalProduct
import LTF.C.RankRule
import LTF.C.Stage
import LTF.C.Height
import LTF.C.Right
import LTF.C.Reflection
import LTF.B.Concrete
import LTF.C.DescentProof
import LTF.B.Embedding
import LTF.C.Alignment
import LTF.B.Generator
import LTF.C.Restriction
import LTF.C.Contract
import LTF.C.Minimum

namespace LTF.C.Hilbert
open LTF
open Formula

/-- Structural renaming of the five constructors. -/
def toB : Formula → B.Fm
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .neg p => .neg (toB p)
  | .imp p q => .imp (toB p) (toB q)
  | .all i p => .all i (toB p)

theorem occurs_toB (i : Nat) (p : Formula) :
    (toB p).free i = p.occurs i := by
  induction p <;> simp_all only [toB,B.Fm.free,occurs]

theorem allowed_toB (i j : Nat) (p : Formula) :
    (toB p).safe i j = p.allowed i j := by
  induction p <;> simp_all only [toB,B.Fm.safe,allowed,occurs_toB]

theorem change_toB (i j : Nat) (p : Formula) :
    (toB p).sub i j = toB (p.change i j) := by
  induction p with
  | all x p ih =>
    simp only [toB,B.Fm.sub,change]
    split <;> simp [ih]
  | _ => simp_all only [toB,B.Fm.sub,change]

theorem bound_toB (p : Formula) :
    B.ZFHelpers.span (toB p) = p.bound := by
  induction p <;> simp_all only [toB,B.ZFHelpers.span,bound]

theorem bind_toB (p : Formula) (i : Nat) :
    B.ZFHelpers.bindBelow (toB p) i = toB (p.bind i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [B.ZFHelpers.bindBelow,Formula.bind,occurs_toB,ih]
    split <;> rfl

theorem close_toB (p : Formula) : B.ZFHelpers.close (toB p) = toB p.closed := by
  rw [B.ZFHelpers.close,bound_toB,bind_toB,closed]

theorem sep_toB (p : Formula) : (B.ZAx.sep (toB p)).form = toB p.separate := by
  unfold separate
  rw [← close_toB, B.ZAx.form, B.ZFHelpers.separation,bound_toB]
  rfl

theorem repl_toB (p : Formula) : (B.ZAx.repl (toB p)).form = toB p.imageAx := by
  unfold imageAx
  rw [← close_toB, B.ZAx.form, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, bound_toB]
  rfl

def origin : {p : Formula} → Leaf p → B.Origin
  | _, .const p q => .k (toB p) (toB q)
  | _, .apply r p q => .s (toB r) (toB p) (toB q)
  | _, .classic p q => .contra (toB p) (toB q)
  | _, .instanceOf i j p _ => .inst i j (toB p)
  | _, .distribute i p q _ => .dist i (toB p) (toB q)
  | _, .refl x => .refl x
  | _, .eqChange i j p _ => .subst i j (toB p)
  | _, .ext => .zf .ext
  | _, .empty => .zf .empty
  | _, .pair => .zf .pair
  | _, .union => .zf .union
  | _, .power => .zf .power
  | _, .infinity => .zf .infinity
  | _, .replacement p => .zf (.repl (toB p))
  | _, .foundation => .zf .foundation
  | _, .separation p => .zf (.sep (toB p))

theorem origin_ok {p : Formula} (h : Leaf p) :
    (origin h).read .zf = some (toB p) := by
  cases h with
  | instanceOf i j p a | eqChange i j p a =>
    simp only [origin, B.Origin.read, allowed_toB, a, ↓reduceIte, change_toB,toB]
  | distribute i p q c =>
    simp only [origin, B.Origin.read, occurs_toB, c, Bool.false_eq_true, ↓reduceIte,toB]
  | separation p => exact congrArg some (sep_toB p)
  | replacement p => exact congrArg some (repl_toB p)
  | _ => rfl

def Checked (p : Formula) := {t : B.Tape // B.check .zf t (toB p) = true}

def single {p} (d : Leaf p) : Checked p :=
  ⟨B.single (origin d) (toB p), B.single_correct (origin_ok d)⟩

def step {p q} (d : Checked (imp p q)) (h : Checked p) : Checked q :=
  ⟨B.applyMP d.val h.val (toB p) (toB q), B.applyMP_correct d.property h.property⟩

def generalize (x : Nat) {p} (d : Checked p) : Checked (all x p) :=
  ⟨B.applyGen d.val x (toB p), B.applyGen_correct x d.property⟩

def compile {p : Formula} (tree : Tree p) : Checked p :=
  Tree.fold (Out := Checked) single step generalize tree

def code {p : Formula} (tree : Tree p) : Nat := B.tapeCode (compile tree).val

theorem checked {p : Formula} (tree : Tree p) :
    B.Prf .zf (code tree) (toB p).code = true := by
  rw [code,B.Prf_code]
  exact (compile tree).property

theorem firstDiagonalPrf :
    B.Prf .zf (code firstDiagonal) (toB diagonal.minimumSentence).code = true :=
  checked firstDiagonal

theorem criticalDiagonalPrf :
    B.Prf .zf (code criticalDiagonal) (toB diagonal.transitiveSentence).code = true :=
  checked criticalDiagonal

theorem code_toB (p : Formula) : (toB p).code = p.number := by
  induction p <;> simp only [toB,B.Fm.code,Formula.number, *] <;> rfl

open LTF.C.Statement

def inputE : B.Unary :=
  ⟨toB embedding,fun i h => (occurs_toB i _).trans (embedding_free i h)⟩

def inputS : B.Unary :=
  ⟨toB sigma,fun i h => (occurs_toB i _).trans (sigma_free i h)⟩

theorem wrapping (e s : Formula) (E S : B.Unary) (he : E.body = toB e) (hs : S.body = toB s) :
    B.X.upper E S = toB (contract e s) := by
  unfold B.X.upper B.X.upperBody B.X.plusTwoNeg
  rw [he,hs]
  rfl

theorem target_toB : B.X.upper inputE inputS = toB target :=
  wrapping embedding sigma _ _ rfl rfl

theorem wrapperCode :
    B.Prf .zf (code toGenerator) (B.Fm.imp (toB pointwise) (B.X.upper inputE inputS)).code = true := by
  rw [target_toB]
  exact checked toGenerator

theorem graphPrf :
    B.Prf .zf (code Restriction.graphAgreement)
      (Restriction.sentence false Restriction.ordered).number = true := by
  rw [← code_toB]
  exact checked Restriction.graphAgreement

theorem tracePrf :
    B.Prf .zf (code Restriction.traceAgreement)
      (Restriction.sentence true Restriction.ordered).number = true := by
  rw [← code_toB]
  exact checked Restriction.traceAgreement

def fromB : B.Fm → Formula
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .neg p => .neg (fromB p)
  | .imp p q => .imp (fromB p) (fromB q)
  | .all x p => .all x (fromB p)

theorem roundtrip (p : B.Fm) : toB (fromB p) = p := by
  induction p <;> simp_all [toB,fromB]

def inputStep (E : B.Unary) := specializes (fromB E.body) embedding
def outputBridge (S : B.Unary) := outputStep sigma (fromB S.body)

def alignment (E S : B.Unary) :
    Tree (imp (inputStep E) (imp (outputBridge S)
      (imp target (contract (fromB E.body) (fromB S.body))))) := by
  apply adapt (embedding_free _ (by decide))
  rw [← occurs_toB,roundtrip]
  exact E.closed _ (by decide)

/-- The conclusion uses the exact unary formulas of the concrete generator.
The premises remain open and are visible under implications. -/
theorem alignmentPrf (E S : B.Unary) :
    B.Prf .zf (code (alignment E S))
      (B.Fm.imp (toB (inputStep E)) (.imp (toB (outputBridge S))
        (.imp (toB target) (B.X.upper E S)))).code = true := by
  rw [wrapping (fromB E.body) (fromB S.body) E S (roundtrip _).symm (roundtrip _).symm]
  exact checked (alignment E S)

theorem concreteRules :
    B.Prf .zf (code (alignment B.embedding B.sigmaHat))
      (B.Fm.imp (toB (inputStep B.embedding)) (.imp (toB (outputBridge B.sigmaHat))
        (.imp (toB target) (B.X.upper B.embedding B.sigmaHat)))).code = true :=
  alignmentPrf B.embedding B.sigmaHat

theorem descentPrf :
    B.Prf .zf (code Descent.containsUnit) Descent.conclusion.number = true := by
  rw [← code_toB]
  exact checked Descent.containsUnit

/-- There are three outstanding ZF derivations. Their conclusion formulas
are parameters of Checked. Only the two fixed logical conversions are
discharged here. -/
def assemble (he : Checked (inputStep B.embedding))
    (hs : Checked (outputBridge B.sigmaHat)) (hp : Checked pointwise) :
    B.UpperInput := by
  let h := step (compile toGenerator) hp
  let out := step (step (step (compile (alignment B.embedding B.sigmaHat)) he) hs) h
  refine ⟨out.val,?_⟩
  rw [wrapping (fromB B.embedding.body) (fromB B.sigmaHat.body) B.embedding B.sigmaHat
        (roundtrip _).symm (roundtrip _).symm]
  exact out.property

theorem heightPrf :
    B.Prf .zf (code Height.unitFromInterpolation) Height.unitSentence.number = true := by
  rw [← code_toB]
  exact checked Height.unitFromInterpolation

theorem transferPrf :
    B.Prf .zf (code Reflection.transfer) Reflection.sentence.number = true := by
  rw [← code_toB]
  exact checked Reflection.transfer

theorem inductionPrf (p : Formula) (h : Induction.Clear p) :
    B.Prf .zf (code (Induction.guardedProof p h)) (Induction.guarded p).number = true := by
  rw [← code_toB]
  exact checked (Induction.guardedProof p h)

theorem rightPrf :
    B.Prf .zf (code Right.rightSurvives) Right.statement.number = true := by
  rw [← code_toB]
  exact checked Right.rightSurvives

end LTF.C.Hilbert

/-!
# Opening the concrete unary embedding formula

The initial slot 0 is the length parameter. The nine new names are those
actually bound in the unary formula. Keeping the numbers fixed lets the
Hilbert proof use the existential elimination rule without any renaming
of the large elementarity matrix.
-/
namespace LTF.C.Hilbert.OpenB
open LTF
open Formula
open LTF.C.Statement

def read {m : Nat} (p : B.ArithGraph.Scoped m) : Formula := fromB p.body

-- 1 and 2 are the domain and target heights. 3 and 4 name their levels.
-- 5 names the embedding. 6 is m+1. 7 is the sequence.
-- 8 and 9 are its first index and initial critical point.
def natArg := read (B.ArithGraph.natural (0 : Fin 1))
def low := read (B.EmbeddingFormula.limit (1 : Fin 3))
def high := read (B.EmbeddingFormula.limit (2 : Fin 3))
def aboveω := read (B.EmbeddingFormula.aboveOmega (1 : Fin 3))
def increasing := read (B.ArithGraph.mem (1 : Fin 3) 2)
def domainStage := read (B.EmbeddingFormula.rankStage (1 : Fin 6) 3)
def targetStage := read (B.EmbeddingFormula.rankStage (2 : Fin 6) 4)
def elementary := read (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4)
def sequenceDomain := read (B.ArithGraph.successor (0 : Fin 8) 6)
def sequenceMap := read (B.EmbeddingFormula.mapsTo (7 : Fin 8) 6 1)
def zeroIndex := read (B.ArithGraph.numeral 0 (8 : Fin 10))
def start := read (B.ArithGraph.entry (7 : Fin 10) 8 9)
def critical := read (B.EmbeddingFormula.firstMoved (5 : Fin 10) 1 9)
def iteration := read (B.ArithGraph.univ
  (B.ArithGraph.arr (B.ArithGraph.mem (8 : Fin 9) 0)
    (B.EmbeddingFormula.iterateAt 7 5 8)))

def initial := conj zeroIndex (conj start critical)
def chain := conj sequenceDomain (conj sequenceMap (conj (ex 8 (ex 9 initial)) iteration))
def structureData := conj domainStage (conj targetStage (conj elementary (ex 6 (ex 7 chain))))
def heights := conj low (conj high (conj aboveω (conj increasing
  (ex 3 (ex 4 (ex 5 structureData))))))
def opened := conj natArg (ex 1 (ex 2 heights))

theorem toB_read {m} (a : B.ArithGraph.Scoped m) : toB (read a) = a.body := roundtrip _
theorem toB_conj (p q) : toB (conj p q) = B.Fm.neg (.imp (toB p) (.neg (toB q))) := rfl
theorem toB_ex (i p) : toB (ex i p) = B.Fm.neg (.all i (.neg (toB p))) := rfl
theorem back (p : Formula) : fromB (toB p) = p := by
  induction p <;> simp_all [toB,fromB]

/-- Definitional identity of the actual formulas, including all tags and
all guards in the subformulas. -/
theorem exact_matrix : fromB B.embedding.body = opened := by
  have k : toB opened = B.embedding.body := by
    simp only [opened,heights,structureData,chain,initial,natArg,low,high,aboveω,
      increasing,domainStage,targetStage,elementary,sequenceDomain,sequenceMap,
      zeroIndex,start,critical,iteration,toB_ex,toB_conj,toB_read]
    rfl
  rw [← k, back]

def prefix1 := [natArg]
def prefix3 := increasing :: aboveω :: high :: low :: prefix1
def prefix6 := elementary :: targetStage :: domainStage :: prefix3
def prefix8 := iteration :: sequenceMap :: sequenceDomain :: prefix6
def context := critical :: start :: zeroIndex :: prefix8

variable {p q r : Formula} {Γ Δ : List Formula} {i j : Nat}

/-- Reassemble two hypotheses as a conjunction, in either order. -/
def join (d : Seq (q::p::Γ) r) : Seq (conj p q::Γ) r :=
  (d.intro.intro.weak.mp Seq.top.first).mp Seq.top.second

def joinLeft (d : Seq (p::q::Γ) r) : Seq (conj p q::Γ) r :=
  (d.intro.intro.weak.mp Seq.top.second).mp Seq.top.first

/-- Discharge one named witness. The freshness conditions concern
exactly the other hypotheses and the final conclusion. -/
def hide (i : Nat) (d : Seq (p::Γ) q) (fr : Fresh i Γ) (fv : q.occurs i = false) :
    Seq (ex i p::Γ) q :=
  Seq.obtainEx Seq.top (d.intro.weak.weak.mp Seq.top)
    (fr.cons (by simp [ex,occurs])) fv

def Bounded (m : Nat) (Γ : List Formula) := ∀ v, m ≤ v → Fresh v Γ

theorem Bounded.extend {m : Nat} (d : Bounded m Γ) (a : B.ArithGraph.Scoped m) :
    Bounded m (read a::Γ) := by
  intro v hv
  apply (d v hv).cons
  rw [read, ← occurs_toB, roundtrip]
  exact a.bounded v hv

theorem Bounded.raise {m n : Nat} (d : Bounded m Γ) (mn : m ≤ n) : Bounded n Γ :=
  fun v hv => d v (Nat.le_trans mn hv)

theorem bound1 : Bounded 1 prefix1 := by
  have nil : Bounded 1 [] := fun _ _ _ h => (List.not_mem_nil h).elim
  exact nil.extend (B.ArithGraph.natural (0 : Fin 1))

theorem bound3 : Bounded 3 prefix3 :=
  ((((bound1.raise (n := 3) (by decide)).extend (B.EmbeddingFormula.limit 1)).extend
    (B.EmbeddingFormula.limit 2)).extend (B.EmbeddingFormula.aboveOmega 1)).extend
      (B.ArithGraph.mem 1 2)

theorem bound6 : Bounded 6 prefix6 :=
  (((bound3.raise (n := 6) (by decide)).extend (B.EmbeddingFormula.rankStage 1 3)).extend
    (B.EmbeddingFormula.rankStage 2 4)).extend (B.EmbeddingFormula.elementary 5 3 4)

theorem bound8 : Bounded 8 prefix8 :=
  (((bound6.raise (n := 8) (by decide)).extend (B.ArithGraph.successor 0 6)).extend
    (B.EmbeddingFormula.mapsTo 7 6 1)).extend (B.ArithGraph.univ
      (B.ArithGraph.arr (B.ArithGraph.mem 8 0) (B.EmbeddingFormula.iterateAt 7 5 8)))

theorem bound10 : Bounded 10 context :=
  (((bound8.raise (n := 10) (by decide)).extend (B.ArithGraph.numeral 0 8)).extend
    (B.ArithGraph.entry 7 8 9)).extend (B.EmbeddingFormula.firstMoved 5 1 9)

theorem freshPair (h : Fresh i Γ) (k : Fresh i Δ) : Fresh i (Γ ++ Δ) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

def UnaryGoal (q : Formula) := ∀ i, i ≠ 0 → q.occurs i = false

/-- Eliminate all nine named witnesses, allowing a closed background.
The iteration binder 8 is local to its own clause. -/
def discharge (g : UnaryGoal q) (closed : Bounded 0 Γ)
    (d : Seq (context ++ Γ) q) : Seq Γ (specializes (fromB B.embedding.body) q) := by
  have fr {m : Nat} {L : List Formula} (b : Bounded m L) (k : Nat) (h : m ≤ k) :
      Fresh k (L ++ Γ) := freshPair (b k h) (closed k (Nat.zero_le k))
  have z : Seq (initial :: (prefix8 ++ Γ)) q := join (join d)
  have u := hide 9 z (fr bound8 9 (by decide)) (g 9 (by decide))
  have v := hide 8 u (fr bound8 8 (by decide)) (g 8 (by decide))
  have c : Seq (chain :: (prefix6 ++ Γ)) q := join (join (joinLeft v))
  have f := hide 7 c (fr bound6 7 (by decide)) (g 7 (by decide))
  have D := hide 6 f (fr bound6 6 (by decide)) (g 6 (by decide))
  have a : Seq (structureData :: (prefix3 ++ Γ)) q := join (join (join D))
  have e := hide 5 a (fr bound3 5 (by decide)) (g 5 (by decide))
  have W := hide 4 e (fr bound3 4 (by decide)) (g 4 (by decide))
  have V := hide 3 W (fr bound3 3 (by decide)) (g 3 (by decide))
  have b : Seq (heights :: (prefix1 ++ Γ)) q := join (join (join (join V)))
  have μ := hide 2 b (fr bound1 2 (by decide)) (g 2 (by decide))
  have l := hide 1 μ (fr bound1 1 (by decide)) (g 1 (by decide))
  have h : Seq (opened::Γ) q := join l
  rw [exact_matrix]
  exact Seq.gen 0 h.intro (closed 0 (Nat.le_refl 0))

def specialize (g : UnaryGoal q) (d : Seq context q) :
    Tree (specializes (fromB B.embedding.body) q) := by
  have h : Bounded 0 [] := fun _ _ _ x => (List.not_mem_nil x).elim
  exact (discharge g h (by simpa using d)).proof

def inputTree (d : Seq context Statement.embedding) :
    Tree (inputStep B.embedding) := specialize embedding_free d

/-- Bind all slots below n. This gives a fixed formula independent of
the sizes of the terms defining the parameterized goal. -/
def block (p : Formula) : Nat → Formula
  | 0 => p
  | n+1 => all n (block p n)

def universal (q : Formula) := block (wrap context q) 10

theorem wrap_fresh (f : Fresh i Γ) (qf : q.occurs i = false) :
    (wrap Γ q).occurs i = false := by
  induction Γ generalizing q with
  | nil => exact qf
  | cons p t ih =>
    apply ih (fun r hr => f r (List.mem_cons_of_mem p hr))
    simp only [occurs, qf, f p List.mem_cons_self, Bool.or_self]

theorem block_fresh (p : Formula) (n v : Nat) (h : n ≤ v → p.occurs v = false) :
    (block p n).occurs v = false := by
  induction n with
  | zero => exact h (Nat.zero_le _)
  | succ n ih =>
    by_cases e : v = n
    · simp only [block,occurs,e, bne_self_eq_false, Bool.false_and]
    · rw [block,occurs,ih (fun k => h (by omega)), Bool.and_false]

theorem universalBound (g : UnaryGoal q) : Bounded 0 [universal q] := by
  intro v _ p h
  obtain rfl := List.mem_singleton.mp h
  exact block_fresh _ _ _ fun hv => wrap_fresh (bound10 v hv) (g v (by omega))

def openBlock (p : Formula) (n : Nat) (h : Seq Γ (block p n)) : Seq Γ p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.spec

def unroll {Γ : List Formula} {q : Formula} (Δ : List Formula) (h : Seq Γ (wrap Δ q)) :
    Seq (Δ ++ Γ) q :=
  match Δ with
  | [] => h
  | p :: t =>
    let r : Seq (t ++ Γ) (imp p q) := unroll (q := imp p q) t h
    r.weak.mp Seq.top

/-- All assumptions of the open sequent occur in the antecedent, and the
conclusion uses the exact unary formula supplied by the generator. -/
def bridge (g : UnaryGoal q) :
    Tree (imp (universal q) (specializes (fromB B.embedding.body) q)) := by
  have s : Seq [universal q] (wrap context q) := openBlock _ 10 Seq.top
  exact (discharge g (universalBound g) (unroll context s)).intro.proof

theorem bridgePrf (g : UnaryGoal q) :
    B.Prf .zf (code (bridge g))
      (B.Fm.imp (toB (universal q)) (.all 0 (.imp B.embedding.body (toB q)))).code = true := by
  have t := checked (bridge g)
  change B.Prf .zf (code (bridge g))
    (B.Fm.imp (toB (universal q)) (.all 0 (.imp (toB (fromB B.embedding.body)) (toB q)))).code = true at t
  rw [roundtrip] at t
  exact t

theorem inputPrf :
    B.Prf .zf (code (bridge embedding_free))
      (B.Fm.imp (toB (universal Statement.embedding))
        (.all 0 (.imp B.embedding.body (toB Statement.embedding)))).code = true :=
  bridgePrf embedding_free

end LTF.C.Hilbert.OpenB

namespace LTF.C.Hilbert.OpenB
open Formula

def tailPremise := conj sequenceDomain (conj sequenceMap iteration)
def tailFormula := imp tailPremise ChainTail.result

/- Extract the actual final two steps. This consumes the mapsTo clause
with exactly the slots used in the embedding axiom. -/
set_option maxRecDepth 4096 in
def tailProof : Tree tailFormula := by
  have h : Seq [tailPremise] tailPremise := Seq.top
  have a : Seq [tailPremise] ChainTail.single := Alpha.convert h.second.first.first.second (by decide)
  have b : Seq [tailPremise] ChainTail.ranged := Alpha.convert h.second.first.second (by decide)
  have c : Seq [tailPremise] ChainTail.iteration := (Seq.mp.liftTree (Alpha.sound 64 iteration ChainTail.iteration (by decide))).mp h.second.second
  have d : Seq [tailPremise] ChainTail.laws := Seq.pair h.first (Seq.pair a (Seq.pair b c))
  exact ((Seq.mp.liftTree ChainTail.triples).mp d).intro.proof

theorem tailPrf :
    LTF.B.Prf .zf (code tailProof) (toB tailFormula).code = true := checked tailProof

end LTF.C.Hilbert.OpenB

/-! The direct test uses the actual input and output formulas without
passing through C's alternate external interpretation. -/
namespace LTF.C.Hilbert.Direct
open LTF Formula
open LTF.C.Statement

def geometry := OpenB.universal (backwards LocalProduct.input)
def arithmetic := outputStep Reduction.output (fromB B.sigmaHat.body)

def exactTarget := contract (fromB B.embedding.body) (fromB B.sigmaHat.body)

theorem literal : B.X.upper B.embedding B.sigmaHat = toB exactTarget :=
  wrapping _ _ _ _ (roundtrip _).symm (roundtrip _).symm

theorem fresh (f : B.Unary) : (fromB f.body).occurs 1 = false := by
  rw [← occurs_toB, roundtrip]
  exact f.closed 1 (by decide)

/-- Cut in the two graph proofs using the same witnesses for all the
occurrences of multiplication, powers, critical points and heights. -/
def join : Tree (imp geometry (imp arithmetic exactTarget)) := by
  have h : Seq [geometry] geometry := Seq.top
  have a := (Seq.mp.liftTree (OpenB.bridge LocalProduct.goal_free)).mp h
  have b := Reduction.combine (fresh B.embedding) (fresh B.sigmaHat)
  exact ((Seq.mp.liftTree b).mp a).intro.proof

theorem joinPrf :
    B.Prf .zf (code join)
      (B.Fm.imp (toB geometry) (.imp (toB arithmetic)
        (B.X.upper B.embedding B.sigmaHat))).code = true := by
  rw [literal]
  exact checked join

def assemble (d : Checked geometry) (r : Checked arithmetic) : B.UpperInput := by
  let out := step (step (compile join) d) r
  refine ⟨out.val,?_⟩
  rw [literal]
  exact out.property

theorem graphReduction :
    B.Prf .zf (code Reduction.reduce) (toB (imp LocalProduct.input Reduction.output)).code = true :=
  checked Reduction.reduce

theorem leastReturn :
    B.Prf .zf (code Orbit.deriveNatural)
      (toB (imp Orbit.laws Orbit.naturalReturn)).code = true :=
  checked Orbit.deriveNatural

theorem rankUnique :
    B.Prf .zf (code RankRule.uniqueness) RankRule.sentence.number = true := by
  rw [← code_toB]
  exact checked RankRule.uniqueness

theorem inductionSets :
    B.Prf .zf (code HeightInduction.derive)
      (toB (imp HeightInduction.bounds HeightInduction.inductionOnSets)).code = true :=
  checked HeightInduction.derive

theorem distribPrf :
    B.Prf .zf (code Distribution.derive)
      (toB (imp Stage.total (imp Distribution.readings Stage.ld))).code = true :=
  checked Distribution.derive

/-- Downstream type test. The proof still carries both explicit tapes.
The list of scheme uses is computed in B on the generated proof. -/
theorem downstream (h : Checked geometry) (a : Checked arithmetic) :
    B.BasicPR (B.d (assemble h a)) ∧ ∀ k,
      B.Prf_TE (B.d (assemble h a) k) (B.sigmaCode k) = true ∧
      B.uses (B.generate (assemble h a) k) = [k+2] :=
  B.concrete_numeric (assemble h a)

theorem escapeProof :
    B.Prf .zf (code Cut.escape) Cut.conclusion.closed.number = true := by
  rw [← code_toB]
  exact checked Cut.escape

theorem squareProof :
    B.Prf .zf (code Squares.fromAlgebra)
      (toB (imp Reduction.data Squares.formula)).code = true :=
  checked Squares.fromAlgebra

end LTF.C.Hilbert.Direct

namespace LTF.C.Hilbert.Direct
open LTF Formula
open LTF.C.Statement

def segmentGoal := backwards LocalProduct.input
def segmentInput := OpenB.universal (imp ChainTail.result segmentGoal)

private theorem closedSegment : OpenB.Bounded 0 [segmentInput] := by
  intro v _ p hp
  obtain rfl := List.mem_singleton.mp hp
  apply OpenB.block_fresh
  intro hv
  apply OpenB.wrap_fresh (OpenB.bound10 v hv)
  have a : ChainTail.result.occurs v = false := by
    simp only [ChainTail.result,ChainTail.witnesses,ChainTail.both,ChainTail.segment,
      ChainTail.value,ChainTail.image,ChainTail.atIndex,EntryCanon.query,Restriction.unordered,
      succAt,iff,ex,conj,occurs, bne]
    <;> grind (splits := 32)
  rw [occurs,a,show segmentGoal.occurs v = false from LocalProduct.goal_free v (by omega)]
  rfl

/-- Supply the last two links from B's own sequence clauses before
discharging the nine witnesses. -/
def useTail : Tree (imp segmentInput (specializes (fromB B.embedding.body) segmentGoal)) := by
  let Γ := OpenB.context ++ [segmentInput]
  have a : Seq Γ OpenB.iteration := Seq.top.weak.weak.weak
  have b : Seq Γ OpenB.sequenceMap := Seq.top.weak.weak.weak.weak
  have c : Seq Γ OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have t := (Seq.mp.liftTree OpenB.tailProof).mp (Seq.pair c (Seq.pair b a))
  have u : Seq [segmentInput] (wrap OpenB.context (imp ChainTail.result segmentGoal)) :=
    OpenB.openBlock _ 10 Seq.top
  have g := (OpenB.unroll OpenB.context u).mp t
  exact (OpenB.discharge LocalProduct.goal_free closedSegment g).intro.proof

def enriched := Stage.bind (conj Reduction.data (conj Squares.formula NoCycles.two)) 58
def readout := outputStep enriched (fromB B.sigmaHat.body)

def enrich : Tree (imp Reduction.output enriched) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have proof := Seq.pair h (Seq.pair ((Seq.mp.liftTree Squares.fromAlgebra).mp h)
    ((Seq.mp.liftTree NoCycles.noTwo).mp h))
  exact Stage.liftBind proof.intro.proof 58

def newJoin : Tree (imp segmentInput (imp readout exactTarget)) := by
  let Γ := [readout,segmentInput]
  have m : Seq Γ segmentInput := Seq.top.weak
  have t : Seq Γ readout := Seq.top
  have d : Seq Γ arithmetic := by
    apply Seq.gen 0 _ (by simp [Fresh,Γ,readout,outputStep,occurs,
      closedSegment 0 (Nat.zero_le _) segmentInput (List.mem_singleton_self _)])
    apply Seq.intro
    apply Seq.intro
    exact (t.spec.weak.mp Seq.top).weak.mp ((Seq.mp.liftTree enrich).mp Seq.top)
  have u := (Seq.mp.liftTree useTail).mp m
  have f := Reduction.combine (fresh B.embedding) (fresh B.sigmaHat)
  exact (((Seq.mp.liftTree f).mp u).mp d).intro.intro.proof

theorem newJoinPrf :
    B.Prf .zf (code newJoin)
      (B.Fm.imp (toB segmentInput) (.imp (toB readout)
        (B.X.upper B.embedding B.sigmaHat))).code = true := by
  rw [literal]
  exact checked newJoin

def withTail (s : Checked segmentInput) (a : Checked readout) : B.UpperInput := by
  let p := step (step (compile newJoin) s) a
  exact ⟨p.val, by rw [literal]; exact p.property⟩

end LTF.C.Hilbert.Direct

/-! B consumes C’s fixed tape. -/
namespace LTF.B.Integration
open LTF.C.Hilbert
open Laver.Arith

theorem direct (h : Checked Direct.geometry) (j : Checked Direct.arithmetic) :
    PA (withTarget.certified (Direct.assemble h j)) :=
  target_PA (Direct.assemble h j)

end LTF.B.Integration

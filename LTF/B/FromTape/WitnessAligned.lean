import LTF.B.FromTape.WitnessElementary
import LTF.B.FromTape.WitnessAlpha
import LTF.B.FromTape.WitnessNormal

/-! Alignment at the concrete E body. In the intermediate formula,
3 is used both for omega and for the source universe in disjoint
scopes. The target uses six distinct names. The only free name, 0,
is the same on the two sides. -/
namespace LTF.B.FromTape.Body.Witness
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (T N inc)
open Index (atBinder indices)

private def j1 := N 1
private def j2 := inc j1
private def j3 := inc j2
private def j4 := inc j3
private def j5 := inc j4
private def j6 := inc j5
private def j7 := inc j6

private def name (x : T) : Normal.Name x := ⟨Body.read (x 0),rfl⟩

private def rightOmega :=
  (Normal.kit.omegaSet (a := j1) (name j1) j4 (name j4)).val

private def rightLimit (a : T) :=
  (Normal.kit.lim (a := a) (name a) j4 (name j4)).val

private def rightStage (l v : T) :=
  (Normal.kit.stage (l := l) (v := v) (name l) (name v) j7 (name j7)).val

private def rightCritical :=
  (Normal.kit.crit (e := j6) (l := j2) (m := N 0)
    (name j6) (name j2) (Normal.numeral 0) j7 (name j7)).val

private def rightElement :=
  (Normal.kit.elem (e := j6) (v := j4) (w := j5)
    (name j6) (name j4) (name j5) j7 (name j7)).val

private def rightData := conj (rightStage j2 j4) (conj (rightStage j3 j5)
  (conj rightElement rightCritical))

private def rightHeights := conj rightOmega (conj (rightLimit j2) (conj (rightLimit j3)
    (conj (mem 1 2) (conj (mem 2 3) (ex 4 (ex 5 (ex 6 rightData)))))))

private theorem exactRight : fromB Reify.matrix = ex 1 (ex 2 (ex 3 rightHeights)) :=
  Normal.read Reify.tailFormula (Normal.kit.tail (m := N 0) (Normal.numeral 0))
    (N 1) (Normal.numeral 1)

private def omegaNormal (n w : Nat) :=
  (Normal.kit.omegaSet (a := N w) (Normal.numeral w) (N n) (Normal.numeral n)).val

private def limitNormal (a n : Nat) :=
  (Normal.kit.lim (a := N a) (Normal.numeral a) (N n) (Normal.numeral n)).val

private def levelNormal (n a v : Nat) :=
  (Normal.kit.stage (l := N a) (v := N v) (Normal.numeral a)
    (Normal.numeral v) (N n) (Normal.numeral n)).val

private def criticalNormal (n e l m : Nat) :=
  (Normal.kit.crit (e := N e) (l := N l) (m := N m) (Normal.numeral e)
    (Normal.numeral l) (Normal.numeral m) (N n) (Normal.numeral n)).val

private def elementNormal (n e v w : Nat) :=
  (Normal.kit.elem (e := N e) (v := N v) (w := N w) (Normal.numeral e)
    (Normal.numeral v) (Normal.numeral w) (N n) (Normal.numeral n)).val

private theorem readOmegaNormal (n w : Nat) :
    fromB (omegaAt n w) = omegaNormal n w :=
  Normal.read (Reify.syntaxKit.omegaSet (a := N w) ())
    (Normal.kit.omegaSet (a := N w) (Normal.numeral w)) (N n) (Normal.numeral n)

private theorem readLimitNormal (a n : Nat) :
    fromB (limitAt a n) = limitNormal a n :=
  Normal.read (Reify.syntaxKit.lim (a := N a) ())
    (Normal.kit.lim (a := N a) (Normal.numeral a)) (N n) (Normal.numeral n)

private theorem readLevelNormal (n a v : Nat) :
    fromB (levelAt n a v) = levelNormal n a v :=
  Normal.read (Reify.syntaxKit.stage (l := N a) (v := N v) () ())
    (Normal.kit.stage (l := N a) (v := N v) (Normal.numeral a) (Normal.numeral v))
      (N n) (Normal.numeral n)

private theorem readCriticalNormal (n e l m : Nat) :
    fromB (criticalAt n e l m) = criticalNormal n e l m :=
  Normal.read (Reify.syntaxKit.crit (e := N e) (l := N l) (m := N m) () () ())
    (Normal.kit.crit (e := N e) (l := N l) (m := N m)
      (Normal.numeral e) (Normal.numeral l) (Normal.numeral m))
    (N n) (Normal.numeral n)

private theorem readElementNormal (n e v w : Nat) :
    fromB (elementaryAt n e v w) = elementNormal n e v w :=
  Normal.read (Reify.syntaxKit.elem (e := N e) (v := N v) (w := N w) () () ())
    (Normal.kit.elem (e := N e) (v := N v) (w := N w)
      (Normal.numeral e) (Normal.numeral v) (Normal.numeral w))
    (N n) (Normal.numeral n)

private def leftH := atBinder 2 (atBinder 1 (atBinder 3 id))
private def rightH := atBinder 3 (atBinder 2 (atBinder 1 id))
private def leftD := atBinder 5 (atBinder 4 (atBinder 3 leftH))
private def rightD := atBinder 6 (atBinder 5 (atBinder 4 rightH))

private theorem joined {σ τ : Nat → Nat} {p q r s : Formula}
    (a : indices σ p = indices τ q) (b : indices σ r = indices τ s) :
    indices σ (conj p r) = indices τ (conj q s) := by
  simp only [conj,Index.indices,a,b]

private theorem closed3 {σ τ : Nat → Nat} (i j k a b c : Nat) {p q : Formula}
    (h : indices (atBinder k (atBinder j (atBinder i σ))) p =
      indices (atBinder c (atBinder b (atBinder a τ))) q) :
    indices σ (ex i (ex j (ex k p))) = indices τ (ex a (ex b (ex c q))) := by
  simp only [ex,Index.indices,h]

private theorem omegaSame : indices leftH (omegaNormal 4 3) = indices rightH rightOmega := rfl

private theorem lowSame :
    indices leftH (limitNormal 1 3) = indices rightH (rightLimit j2) := rfl

private theorem highSame :
    indices leftH (limitNormal 2 3) = indices rightH (rightLimit j3) := rfl

private theorem domainSame :
    indices leftD (levelNormal 6 1 3) = indices rightD (rightStage j2 j4) := rfl

private theorem targetSame :
    indices leftD (levelNormal 6 2 4) = indices rightD (rightStage j3 j5) := rfl

private theorem chainSame :
    indices leftD (criticalNormal 6 5 1 0) = indices rightD rightCritical := rfl

/- Share the four subgoals under the arity and the three relations.
Otherwise normalizing the two truth clauses, language, agreement and
function tests all in one declaration forces the whole matrix at once. -/
private def lhs : Formula → Formula
  | .neg (.imp p (.neg _)) => p
  | p => p

private def rhs : Formula → Formula
  | .neg (.imp _ (.neg q)) => q
  | p => p

private def unpack : Formula → Formula
  | .neg (.all _ (.neg p)) => p
  | p => p

private def premise (p : Formula) : Formula :=
  match rhs p with
  | .all _ (.imp a _) => a
  | _ => p

private def relations (p : Formula) : Formula :=
  match rhs p with
  | .all _ (.imp _ b) => unpack (unpack (unpack b))
  | _ => p

private def leftElement := elementNormal 6 5 3 4

private def leftN := atBinder 6 leftD
private def rightN := atBinder 7 rightD
private def leftT := atBinder 9 (atBinder 8 (atBinder 7 leftN))
private def rightT := atBinder 10 (atBinder 9 (atBinder 8 rightN))
private def leftR := relations leftElement
private def rightR := relations rightElement

private theorem functionSame :
    indices leftD (lhs leftElement) = indices rightD (lhs rightElement) := rfl

private theorem guardSame :
    indices leftN (premise leftElement) = indices rightN (premise rightElement) := rfl

private theorem languageSame :
    indices leftT (lhs leftR) = indices rightT (lhs rightR) := rfl

private theorem truthSame :
    indices leftT (lhs (rhs leftR)) = indices rightT (lhs (rhs rightR)) := rfl

private theorem upperTruthSame :
    indices leftT (lhs (rhs (rhs leftR))) = indices rightT (lhs (rhs (rhs rightR))) := rfl

private theorem agreementSame :
    indices leftT (rhs (rhs (rhs leftR))) = indices rightT (rhs (rhs (rhs rightR))) := rfl

private theorem allImp {σ τ : Nat → Nat} (i j : Nat) {p q r s : Formula}
    (a : indices (atBinder i σ) p = indices (atBinder j τ) q)
    (b : indices (atBinder i σ) r = indices (atBinder j τ) s) :
    indices σ (all i (imp p r)) = indices τ (all j (imp q s)) := by
  simp only [Index.indices,a,b]

private theorem elementSame :
    indices leftD (elementNormal 6 5 3 4) = indices rightD rightElement := by
  have h : indices leftT leftR = indices rightT rightR :=
    joined languageSame (joined truthSame (joined upperTruthSame agreementSame))
  have r : indices leftN (ex 7 (ex 8 (ex 9 leftR))) =
      indices rightN (ex 8 (ex 9 (ex 10 rightR))) := closed3 7 8 9 8 9 10 h
  exact joined functionSame (allImp (σ := leftD) (τ := rightD) 6 7 guardSame r)

private theorem dataSame : indices leftD structures = indices rightD rightData := by
  change indices leftD (conj (fromB (levelAt 6 1 3))
    (conj (fromB (levelAt 6 2 4))
      (conj (fromB (elementaryAt 6 5 3 4)) (fromB (criticalAt 6 5 1 0))))) = _
  rw [readLevelNormal,readLevelNormal,readElementNormal,readCriticalNormal]
  exact joined domainSame (joined targetSame (joined elementSame chainSame))

theorem identical : indices id aligned = indices id (fromB Reify.matrix) := by
  rw [exactRight]
  change indices id (ex 3 (ex 1 (ex 2
    (conj (fromB (omegaAt 4 3)) (conj (fromB (limitAt 1 3))
      (conj (fromB (limitAt 2 3)) (conj (mem 3 1)
        (conj (mem 1 2) (ex 3 (ex 4 (ex 5 structures))))))))))) = _
  rw [readOmegaNormal,readLimitNormal,readLimitNormal]
  have h : indices leftH (ex 3 (ex 4 (ex 5 structures))) =
      indices rightH (ex 4 (ex 5 (ex 6 rightData))) :=
    closed3 3 4 5 4 5 6 dataSame
  have w : indices leftH (mem 3 1) = indices rightH (mem 1 2) := rfl
  have l : indices leftH (mem 1 2) = indices rightH (mem 2 3) := rfl
  exact closed3 3 1 2 1 2 3
    (joined omegaSame (joined lowSame (joined highSame (joined w (joined l h)))))


def «renaming» : Arrow aligned (fromB Reify.matrix) := Index.sound identical

private def hypotheses : Seq OpenB.context OpenB.heights := by
  have h0 : Seq OpenB.context OpenB.critical := Seq.top
  have h1 : Seq OpenB.context OpenB.start := Seq.top.weak
  have h2 : Seq OpenB.context OpenB.zeroIndex := Seq.top.weak.weak
  have h3 : Seq OpenB.context OpenB.iteration := Seq.top.weak.weak.weak
  have h4 : Seq OpenB.context OpenB.sequenceMap := Seq.top.weak.weak.weak.weak
  have h5 : Seq OpenB.context OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have h6 : Seq OpenB.context OpenB.elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have h7 : Seq OpenB.context OpenB.targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have h8 : Seq OpenB.context OpenB.domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have h9 : Seq OpenB.context OpenB.increasing := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h10 : Seq OpenB.context OpenB.aboveω := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h11 : Seq OpenB.context OpenB.high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h12 : Seq OpenB.context OpenB.low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have start : Seq OpenB.context OpenB.initial := h2.pair (h1.pair h0)
  have c : Seq OpenB.context OpenB.chain :=
    h5.pair (h4.pair ((Seq.witness 8 (Seq.witness 9 start)).pair h3))
  have data : Seq OpenB.context OpenB.structureData :=
    h8.pair (h7.pair (h6.pair (Seq.witness 6 (Seq.witness 7 c))))
  exact h12.pair (h11.pair (h10.pair (h9.pair
    (Seq.witness 3 (Seq.witness 4 (Seq.witness 5 data))))))

def named : Seq OpenB.context (fromB Reify.matrix) :=
  (Seq.mp.liftTree «renaming»).mp
    ((Seq.mp.liftTree (fromHeights elementary).intro.proof).mp hypotheses)

theorem wholeShape :
    fromB Reify.whole = conj Natural.original (fromB Reify.matrix) := rfl

def direct : Tree (imp (fromB B.embedding.body) (fromB Reify.whole)) := by
  rw [Body.split,wholeShape]
  exact both Natural.towardsOriginal (follow alignedWitness «renaming»)

def tape : B.Tape := (compile direct).val

theorem tape_check : B.check .zf tape (.imp B.embedding.body Reify.whole) = true := by
  have h : B.check .zf tape
      (toB (imp (fromB B.embedding.body) (fromB Reify.whole))) = true :=
    (compile direct).property
  simpa only [toB,roundtrip] using h

open LTF.A.Model LTF.I.Direct
open Laver.Arith (Proof)

theorem body {M : Type} [Ops M] [IsPA M] :
    Implies (num B.embedding.body.code : M) Source.embeddingCode :=
  Body.lift Reify.whole_code tape_check

theorem retainAll_PA :
    Proof [] (.imp independent.proof (.ex (A.Outer.bin prfTE (.var 0) (.var 1)))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro proof
  obtain ⟨p,_,_,hp⟩ := retain body ρ proof
  rw [sat_ex]
  refine ⟨p,?_⟩
  rw [binary]
  exact hp

#check named
#check tape_check
#check body
#check retainAll_PA
#print axioms identical
#print axioms named
#print axioms tape_check
#print axioms body
#print axioms retainAll_PA

end LTF.B.FromTape.Body.Witness

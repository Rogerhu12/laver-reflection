import LTF.EXPORT.SchemeBodyElementary
import LTF.EXPORT.SchemeBodyAlpha

/-! Alignment at the concrete E body. In the intermediate formula,
3 is used both for omega and for the source universe in disjoint
scopes. The target uses six distinct names. The only free name, 0,
is the same on the two sides. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (T N inc)
open LTF.EXPORT.SchemeCode
open Index (atBinder indices)

private def j1 := N 1
private def j2 := inc j1
private def j3 := inc j2
private def j4 := inc j3
private def j5 := inc j4
private def j6 := inc j5
private def j7 := inc j6

private def rightOmega :=
  let p : Reify.Exact (LaverReflection.omegaZ j1) := Reify.syntaxKit.omegaSet (a := j1) ()
  fromB (p j4).val

private def rightLimit (a : T) :=
  let p : Reify.Exact (LaverReflection.limitZ a) := Reify.syntaxKit.lim (a := a) ()
  fromB (p j4).val

private def rightStage (l v : T) :=
  let p : Reify.Exact (LaverReflection.level l v) :=
    Reify.syntaxKit.stage (l := l) (v := v) () ()
  fromB (p j7).val

private def rightCritical :=
  let p : Reify.Exact (LaverReflection.critical j6 j2 (N 0)) :=
    Reify.syntaxKit.crit (e := j6) (l := j2) (m := N 0) () () ()
  fromB (p j7).val

private def rightElement :=
  let p : Reify.Exact (LaverReflection.elementary j6 j4 j5) :=
    Reify.syntaxKit.elem (e := j6) (v := j4) (w := j5) () () ()
  fromB (p j7).val

private def rightData := conj (rightStage j2 j4) (conj (rightStage j3 j5)
  (conj rightElement rightCritical))

private def rightHeights := conj rightOmega (conj (rightLimit j2) (conj (rightLimit j3)
    (conj (mem 1 2) (conj (mem 2 3) (ex 4 (ex 5 (ex 6 rightData)))))))

private theorem exactRight : fromB Reify.matrix = ex 1 (ex 2 (ex 3 rightHeights)) := rfl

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

private theorem omegaSame : indices leftH (fromB (omegaAt 4 3)) = indices rightH rightOmega := rfl

private theorem lowSame :
    indices leftH (fromB (limitAt 1 3)) = indices rightH (rightLimit j2) := rfl

private theorem highSame :
    indices leftH (fromB (limitAt 2 3)) = indices rightH (rightLimit j3) := rfl

private theorem domainSame :
    indices leftD (fromB (levelAt 6 1 3)) = indices rightD (rightStage j2 j4) := rfl

private theorem targetSame :
    indices leftD (fromB (levelAt 6 2 4)) = indices rightD (rightStage j3 j5) := rfl

private theorem chainSame :
    indices leftD (fromB (criticalAt 6 5 1 0)) = indices rightD rightCritical := rfl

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

private def leftElement := fromB (elementaryAt 6 5 3 4)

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
    indices leftD (fromB (elementaryAt 6 5 3 4)) = indices rightD rightElement := by
  have h : indices leftT leftR = indices rightT rightR :=
    joined languageSame (joined truthSame (joined upperTruthSame agreementSame))
  have r : indices leftN (ex 7 (ex 8 (ex 9 leftR))) =
      indices rightN (ex 8 (ex 9 (ex 10 rightR))) := closed3 7 8 9 8 9 10 h
  exact joined functionSame (allImp (σ := leftD) (τ := rightD) 6 7 guardSame r)

private theorem dataSame : indices leftD structures = indices rightD rightData :=
  joined domainSame (joined targetSame (joined elementSame chainSame))

theorem identical : indices id aligned = indices id (fromB Reify.matrix) := by
  rw [exactRight]
  have h : indices leftH (ex 3 (ex 4 (ex 5 structures))) =
      indices rightH (ex 4 (ex 5 (ex 6 rightData))) :=
    closed3 3 4 5 4 5 6 dataSame
  have w : indices leftH (mem 3 1) = indices rightH (mem 1 2) := rfl
  have l : indices leftH (mem 1 2) = indices rightH (mem 2 3) := rfl
  exact closed3 3 1 2 1 2 3
    (joined omegaSame (joined lowSame (joined highSame (joined w (joined l h)))))


/-- Equality of bound-name indices is symmetric; the compiler below
uses that actual equality to build the reverse alpha proof. -/
def renamingBack : Arrow (fromB Reify.matrix) aligned := Index.sound identical.symm

theorem wholeShape :
    fromB Reify.body = conj Natural.original (fromB Reify.matrix) := rfl

def directBack : Tree (imp (fromB Reify.body) (fromB B.embedding.body)) := by
  rw [implementationSplit,wholeShape]
  exact both Natural.towardsFormal (follow renamingBack (alignedBack elementaryBack))

def tape : B.Tape := (compile directBack).val

theorem tapeCheck : B.check .zf tape (.imp Reify.body B.embedding.body) = true := by
  have h := (compile directBack).property
  rw [toB,roundtrip,roundtrip] at h
  exact h

#check tapeCheck
#print axioms identical
#print axioms directBack
#print axioms tapeCheck

end LTF.EXPORT.SchemeBody

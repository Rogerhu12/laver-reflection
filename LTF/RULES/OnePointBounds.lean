import LTF.RULES.OnePointZF
import LTF.I.InternalReading
import LTF.B.Embedding

/-! Small literal bounds used for the original low-peak proof analysis.
The tower index in this file is an external, fixed natural number. All
formula operands, proof codes, and program inputs remain model elements. -/
namespace LTF.RULES.OnePoint.Bounds
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Diagonal (atom)
open LTF.I.Translate.Internal
open RawTree

variable {M : Type} [Ops M] [IsPA M]

def tower : Nat → M
  | 0 => num 0
  | n + 1 => pow (num 2) (tower n)

def limit : M := tower 11
def proofLimit : M := tower 13

theorem towerMono {a b : Nat} (small : a ≤ b) :
    le (tower a : M) (tower b) := by
  induction b generalizing a with
  | zero =>
    have same : a = 0 := by omega
    subst a
    exact le_refl _
  | succ b ih =>
    cases a with
    | zero => exact zero_le _
    | succ a => exact pow_le_pow_two (ih (Nat.le_of_succ_le_succ small))

theorem pairPower (a b : M) : le (pow (num 2) a) (pair a b) :=
  le_mul_of_pos_right _ (zero_lt_succ _)

theorem unaryPower (tag : Nat) (a : M) :
    le (pow (num 2) a) (unary tag a) :=
  le_trans (pairPower a (num 0))
    (le_of_lt (snd_lt_pair (num tag) (pair a (num 0))))

theorem leftPower (tag : Nat) (a b : M) :
    le (pow (num 2) a) (bin tag a b) :=
  le_trans (pairPower a (pair b (num 0)))
    (le_of_lt (snd_lt_pair (num tag) (pair a (pair b (num 0)))))

theorem rightPower (tag : Nat) (a b : M) :
    le (pow (num 2) b) (bin tag a b) :=
  le_trans (pairPower b (num 0))
    (le_of_lt (lt_trans (snd_lt_pair a (pair b (num 0)))
      (snd_lt_pair (num tag) (pair a (pair b (num 0))))))

theorem unaryChild (tag : Nat) (a : M) : lt a (unary tag a) :=
  lt_of_lt_of_le (lt_two_pow_self a) (unaryPower tag a)

theorem leftChild (tag : Nat) (a b : M) : lt a (bin tag a b) :=
  lt_of_lt_of_le (lt_two_pow_self a) (leftPower tag a b)

theorem rightChild (tag : Nat) (a b : M) : lt b (bin tag a b) :=
  lt_of_lt_of_le (lt_two_pow_self b) (rightPower tag a b)

theorem unaryLift {n : Nat} {a : M} (bound : le (tower n) a) (tag : Nat) :
    le (tower (n + 1)) (unary tag a) :=
  le_trans (pow_le_pow_two bound) (unaryPower tag a)

theorem leftLift {n : Nat} {a : M} (bound : le (tower n) a) (tag : Nat) (b : M) :
    le (tower (n + 1)) (bin tag a b) :=
  le_trans (pow_le_pow_two bound) (leftPower tag a b)

theorem rightLift {n : Nat} {b : M} (bound : le (tower n) b) (tag : Nat) (a : M) :
    le (tower (n + 1)) (bin tag a b) :=
  le_trans (pow_le_pow_two bound) (rightPower tag a b)

theorem conjRightLift {n : Nat} {b : M} (bound : le (tower n) b) (a : M) :
    le (tower (n + 3)) (conj a b) :=
  unaryLift (rightLift (unaryLift bound 2) 3 a) 2

theorem someLift {n : Nat} {a : M} (bound : le (tower n) a) (x : M) :
    le (tower (n + 3)) (someAt x a) :=
  unaryLift (rightLift (unaryLift bound 2) 4 x) 2

theorem locLift {n : Nat} {a : M} (bound : le (tower n) a) (i : Nat) (x : M) :
    le (tower (n + 6)) (loc i x a) :=
  someLift (conjRightLift bound (bin 0 (num i) x)) (num i)

private theorem pairMono {a b c d : M}
    (left : le a c) (right : le b d) :
    le (pair a b) (pair c d) := by
  unfold pair
  exact le_trans
    (mul_le_mul_right (pow_le_pow_two left) _)
    (mul_le_mul_left
      (add_le_add_right (mul_le_mul_left right (num 2)) (num 1)) _)

private theorem atomMinimum (tag : Nat) (a b : M) :
    le (num 7) (bin tag a b) := by
  have lower : le (bin 0 (num 0) (num 0) : M) (bin tag a b) :=
    pairMono (zero_le (num tag))
      (pairMono (zero_le a) (pairMono (zero_le b) (le_refl (num 0))))
  have exactValue : (bin 0 (num 0) (num 0) : M) = num 7 :=
    sound (A.Outer.norm (Choice.atomT 0 (.num 0) (.num 0) : Laver.Arith.Term 0))
      Fin.elim0
  rwa [exactValue] at lower

/-- A fixed-template measure. It is not an internal syntax induction. -/
def depth : B.Fm → Nat
  | .eq _ _ | .mem _ _ => 3
  | .neg a | .all _ a => depth a + 1
  | .imp a b => max (depth a) (depth b) + 1

private theorem binaryCode (k i j : Nat) :
    (num (B.node k [i,j]) : M) = bin k (num i) (num j) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

private theorem negativeCode (a : Nat) :
    (num (B.node 2 [a]) : M) = unary 2 (num a) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

theorem literalDepth (a : B.Fm) :
    le (tower (depth a) : M) (num a.code) := by
  induction a with
  | eq i j =>
    have four : (tower 3 : M) = num 4 := by
      simp only [tower,← num_pow]
    rw [depth,four,B.Fm.code,binaryCode]
    exact le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 7)))
      (atomMinimum 0 _ _)
  | mem i j =>
    have four : (tower 3 : M) = num 4 := by
      simp only [tower,← num_pow]
    rw [depth,four,B.Fm.code,binaryCode]
    exact le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 7)))
      (atomMinimum 1 _ _)
  | neg a ih =>
    rw [depth,B.Fm.code,negativeCode]
    exact unaryLift ih 2
  | imp a b ih jh =>
    rw [depth,B.Fm.code,binaryCode]
    by_cases small : depth a ≤ depth b
    · rw [Nat.max_eq_right small]
      exact rightLift jh 3 _
    · have other : depth b ≤ depth a := by omega
      rw [Nat.max_eq_left other]
      exact leftLift ih 3 _
  | all i a ih =>
    rw [depth,B.Fm.code,binaryCode]
    exact rightLift ih 4 _

theorem literalLarge {a : B.Fm} (deep : 11 ≤ depth a) :
    le (limit : M) (num a.code) :=
  le_trans (towerMono deep) (literalDepth a)

theorem pairLarge : le (limit : M) (num B.ZAx.pair.form.code) :=
  literalLarge (by decide)

theorem powerLarge : le (limit : M) (num B.ZAx.power.form.code) :=
  literalLarge (by decide)

theorem infinityLarge : le (limit : M) (num B.ZAx.infinity.form.code) :=
  literalLarge (by decide)

theorem naturalLiteralLarge :
    le (limit : M) (num (B.ArithGraph.natural (m := 1) 0).body.code) :=
  literalLarge (by decide)

theorem zeroLarge (z : M) : le limit (LTF.I.Translate.Internal.emptyAt z) := by
  have h : le (tower 5 : M) (num (B.nm 0 0).code) := literalDepth (B.nm 0 0)
  exact locLift h 0 z

theorem locChild (i : Nat) (x p : M) : lt p (loc i x p) :=
  lt_trans (unaryChild 2 p)
    (lt_trans (rightChild 3 _ _) (lt_trans (unaryChild 2 _)
      (lt_trans (unaryChild 2 _) (lt_trans (rightChild 4 _ _) (unaryChild 2 _)))))

theorem naturalLarge (x : M) : le limit (natural x) :=
  le_trans naturalLiteralLarge (le_of_lt (locChild 0 x _))

theorem conjLeft (a b : M) : lt a (conj a b) :=
  lt_trans (leftChild 3 a _) (unaryChild 2 _)

theorem conjRight (a b : M) : lt b (conj a b) :=
  lt_trans (unaryChild 2 b) (lt_trans (rightChild 3 a _) (unaryChild 2 _))

theorem someChild (x a : M) : lt a (someAt x a) :=
  lt_trans (unaryChild 2 a) (lt_trans (rightChild 4 x _) (unaryChild 2 _))

theorem wrapLarge (d p : M) : le limit (wrap d p) :=
  le_trans (naturalLarge (high d))
    (le_of_lt (lt_trans (conjLeft _ _) (someChild _ _)))

theorem succChild (j z p : M) : lt p (LTF.I.Translate.Internal.succAt j z p) :=
  lt_trans (conjLeft _ _) (someChild _ _)

theorem twoLeft (j p q r : M) : lt p (twoAt j p q r) :=
  lt_trans (conjLeft _ _) (lt_trans (someChild _ _) (someChild _ _))

theorem allLeft (d p q : M) : lt p (allAt d p q) :=
  lt_trans (conjLeft _ _) (someChild _ _)

theorem exLeft (d p q : M) : lt p (exAt d p q) :=
  lt_trans (conjLeft _ _) (someChild _ _)

private theorem negativeLiteral (a : B.Fm) :
    lt (num a.code : M) (num (B.Fm.neg a).code) := by
  rw [B.Fm.code,negativeCode]
  exact unaryChild 2 _

private theorem leftLiteral (a b : B.Fm) :
    lt (num a.code : M) (num (B.Fm.imp a b).code) := by
  rw [B.Fm.code,binaryCode]
  exact leftChild 3 _ _

theorem embeddingLarge : le (limit : M) (num B.embedding.body.code) := by
  change le limit
    (num (B.Fm.neg (.imp (B.ArithGraph.natural (m := 1) 0).body (.neg _))).code)
  exact le_trans naturalLiteralLarge
    (le_of_lt (lt_trans (leftLiteral _ _) (negativeLiteral _)))

theorem instanceLarge {input output : M}
    (run : Runs (B.Raw.instanceCode B.embedding) input output) :
    le limit output := by
  unfold B.Raw.instanceCode B.Raw.ZACode.packA at run
  obtain ⟨a,ha,rfl⟩ := oneRead 2 run
  obtain ⟨i,b,_,hb,rfl⟩ := twoRead 4 ha
  obtain ⟨c,d,_,hd,rfl⟩ := twoRead 3 hb
  obtain ⟨body,read,rfl⟩ := oneRead 2 hd
  rw [runLit read]
  exact le_trans embeddingLarge (le_of_lt
    (lt_trans (unaryChild 2 _)
      (lt_trans (rightChild 3 _ _)
        (lt_trans (rightChild 4 _ _) (unaryChild 2 _)))))

/-- Every row contains two exponential layers above its conclusion. -/
theorem rowPower (q rule tail : M) :
    le (pow (num 2) (pow (num 2) q)) (row q rule tail) :=
  le_trans (pow_le_pow_two (leftPower 0 q rule))
    (pairPower (bin 0 q rule) tail)

theorem rowSmall {q rule tail : M} (small : lt (row q rule tail) proofLimit) :
    lt q limit := by
  apply Classical.byContradiction
  intro no
  have lower := le_trans
    (pow_le_pow_two (pow_le_pow_two (le_of_not_lt no))) (rowPower q rule tail)
  exact not_lt_of_le lower small

theorem smallZF {origin output : M}
    (checked : Runs B.Raw.zf (pair origin output) (num 1))
    (small : lt output limit) : OnePoint.Holds output := by
  rcases OnePoint.rawZF checked with yes | pairEq | powerEq | infinityEq
  · exact yes
  · exact (not_lt_of_le pairLarge (pairEq ▸ small)).elim
  · exact (not_lt_of_le powerLarge (powerEq ▸ small)).elim
  · exact (not_lt_of_le infinityLarge (infinityEq ▸ small)).elim

#print axioms literalDepth
#print axioms zeroLarge
#print axioms wrapLarge
#print axioms instanceLarge
#print axioms rowSmall
#print axioms smallZF
end LTF.RULES.OnePoint.Bounds

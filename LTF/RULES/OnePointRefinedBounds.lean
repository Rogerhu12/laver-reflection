import LTF.RULES.OnePointBounds

/-! The lower proof bound uses the actual fixed variable indices and
the constructors outside a closed arithmetic value. No change is made
to the one-point interpretation, the checker or the selected trial. -/
namespace LTF.RULES.OnePoint.RefinedBounds
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.I.Translate.Internal
open RawTree
variable {M : Type} [Ops M] [IsPA M]

def limit : M := Bounds.tower 15
def proofLimit : M := Bounds.tower 17

private theorem pairMono {a b c d : M} (left : le a c) (right : le b d) :
    le (pair a b) (pair c d) := by
  unfold pair
  exact le_trans (mul_le_mul_right (pow_le_pow_two left) _)
    (mul_le_mul_left
      (add_le_add_right (mul_le_mul_left right (num 2)) (num 1)) _)

private theorem binaryCode (k i j : Nat) :
    (num (B.node k [i,j]) : M) = bin k (num i) (num j) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

private theorem negativeCode (a : Nat) :
    (num (B.node 2 [a]) : M) = unary 2 (num a) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

private theorem atomFour (tag i j : Nat) (large : 2 ≤ i) :
    le (Bounds.tower 4 : M) (bin tag (num i) (num j)) := by
  have lower : le (num 2 : M) (num i) := by
    rcases Nat.lt_or_eq_of_le large with strict|same
    · exact le_of_lt (num_lt.mpr strict)
    rw [same]
    exact le_refl _
  have bound : le (bin 0 (num 2) (num 0) : M)
      (bin tag (num i) (num j)) :=
    pairMono (zero_le _) (pairMono lower (pairMono (zero_le _) (le_refl _)))
  have initial : (bin 0 (num 2) (num 0) : M) = num 25 :=
    sound (A.Outer.norm (Choice.atomT 0 (.num 2) (.num 0) : Laver.Arith.Term 0))
      Fin.elim0
  have four : (Bounds.tower 4 : M) = num 16 := by
    simp only [Bounds.tower,← num_pow]
  rw [four]
  rw [initial] at bound
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 16 < 25))) bound

/-- The only extra information in this fixed-template measure is the
literal first variable index at an atom. -/
def measure : B.Fm → Nat
  | .eq i _ | .mem i _ => if 2 ≤ i then 4 else 3
  | .neg a | .all _ a => measure a + 1
  | .imp a b => max (measure a) (measure b) + 1

theorem literalMeasure (a : B.Fm) :
    le (Bounds.tower (measure a) : M) (num a.code) := by
  induction a with
  | eq i j =>
    by_cases large : 2 ≤ i
    · simp only [measure,if_pos large,B.Fm.code,binaryCode]
      exact atomFour 0 i j large
    · simp only [measure,if_neg large]
      exact Bounds.literalDepth (.eq i j)
  | mem i j =>
    by_cases large : 2 ≤ i
    · simp only [measure,if_pos large,B.Fm.code,binaryCode]
      exact atomFour 1 i j large
    · simp only [measure,if_neg large]
      exact Bounds.literalDepth (.mem i j)
  | neg a ih =>
    rw [measure,B.Fm.code,negativeCode]
    exact Bounds.unaryLift ih 2
  | imp a b ih jh =>
    rw [measure,B.Fm.code,binaryCode]
    by_cases small : measure a ≤ measure b
    · rw [Nat.max_eq_right small]
      exact Bounds.rightLift jh 3 _
    · have other : measure b ≤ measure a := by omega
      rw [Nat.max_eq_left other]
      exact Bounds.leftLift ih 3 _
  | all i a ih =>
    rw [measure,B.Fm.code,binaryCode]
    exact Bounds.rightLift ih 4 _

theorem literalLarge {a : B.Fm} (deep : 15 ≤ measure a) :
    le (limit : M) (num a.code) :=
  le_trans (Bounds.towerMono deep) (literalMeasure a)

theorem pairLarge : le (limit : M) (num B.ZAx.pair.form.code) :=
  literalLarge (by decide)

theorem powerLarge : le (limit : M) (num B.ZAx.power.form.code) :=
  literalLarge (by decide)

theorem infinityLarge : le (limit : M) (num B.ZAx.infinity.form.code) :=
  literalLarge (by decide)

theorem naturalLiteralLarge :
    le (limit : M) (num (B.ArithGraph.natural (m := 1) 0).body.code) :=
  literalLarge (by decide)

theorem naturalLarge (x : M) : le limit (natural x) :=
  le_trans naturalLiteralLarge (le_of_lt (Bounds.locChild 0 x _))

theorem wrapLarge (d p : M) : le limit (wrap d p) :=
  le_trans (naturalLarge (high d))
    (le_of_lt (lt_trans (Bounds.conjLeft _ _) (Bounds.someChild _ _)))

private theorem conjLeftLift {n : Nat} {p : M}
    (low : le (Bounds.tower n) p) (q : M) :
    le (Bounds.tower (n + 2)) (conj p q) :=
  Bounds.unaryLift (Bounds.leftLift low 3 (unary 2 q)) 2

/-- A closed arithmetic value keeps its old tower-eleven lower bound;
the two existential wrappers and conjunction are now charged. -/
theorem twoLarge {p : M} (low : le Bounds.limit p) (j q r : M) :
    le limit (twoAt j p q r) := by
  have wrapped : le (Bounds.tower 19) (twoAt j p q r) :=
    Bounds.someLift (Bounds.someLift (conjLeftLift (n := 11) low (conj q r))
      (high (S j))) (high j)
  exact le_trans (Bounds.towerMono (by decide : 15 ≤ 19)) wrapped

theorem allLarge {p : M} (low : le Bounds.limit p) (d q : M) :
    le limit (allAt d p q) := by
  have wrapped : le (Bounds.tower 16) (allAt d p q) :=
    Bounds.someLift (conjLeftLift (n := 11) low
      (bin 4 (high d) (bin 3 (guardAt d) q))) (high (S d))
  exact le_trans (Bounds.towerMono (by decide : 15 ≤ 16)) wrapped

theorem exLarge {p : M} (low : le Bounds.limit p) (d q : M) :
    le limit (exAt d p q) := by
  have wrapped : le (Bounds.tower 16) (exAt d p q) :=
    Bounds.someLift (conjLeftLift (n := 11) low
      (someAt (high d) (conj (guardAt d) q))) (high (S d))
  exact le_trans (Bounds.towerMono (by decide : 15 ≤ 16)) wrapped

private theorem negativeLiteral (a : B.Fm) :
    lt (num a.code : M) (num (B.Fm.neg a).code) := by
  rw [B.Fm.code,negativeCode]
  exact Bounds.unaryChild 2 _

private theorem leftLiteral (a b : B.Fm) :
    lt (num a.code : M) (num (B.Fm.imp a b).code) := by
  rw [B.Fm.code,binaryCode]
  exact Bounds.leftChild 3 _ _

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
    (lt_trans (Bounds.unaryChild 2 _)
      (lt_trans (Bounds.rightChild 3 _ _)
        (lt_trans (Bounds.rightChild 4 _ _) (Bounds.unaryChild 2 _)))))

theorem rowSmall {q rule tail : M} (small : lt (row q rule tail) proofLimit) :
    lt q limit := by
  apply Classical.byContradiction
  intro no
  have lower := le_trans
    (pow_le_pow_two (pow_le_pow_two (le_of_not_lt no))) (Bounds.rowPower q rule tail)
  exact not_lt_of_le lower small

theorem smallZF {origin output : M}
    (checked : Runs B.Raw.zf (pair origin output) (num 1))
    (small : lt output limit) : OnePoint.Holds output := by
  rcases OnePoint.rawZF checked with yes | pairEq | powerEq | infinityEq
  · exact yes
  · exact (not_lt_of_le pairLarge (pairEq ▸ small)).elim
  · exact (not_lt_of_le powerLarge (powerEq ▸ small)).elim
  · exact (not_lt_of_le infinityLarge (infinityEq ▸ small)).elim

#print axioms literalMeasure
#print axioms powerLarge
#print axioms twoLarge
#print axioms smallZF
end LTF.RULES.OnePoint.RefinedBounds

import LTF.EXPORT.SharedPrimitive

/-! Bounds on every name in the actual scoped arithmetic syntax.
Each graph constructor reuses the bounds of its constituents. -/
namespace LTF.EXPORT.Shared.PrimitiveBounds
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape

private theorem eqBound {i j b : Nat} (hi : i < b) (hj : j < b) :
    (eq i j).bound ≤ b := by
  change max i j + 1 ≤ b
  omega

private theorem memBound {i j b : Nat} (hi : i < b) (hj : j < b) :
    (mem i j).bound ≤ b := by
  change max i j + 1 ≤ b
  omega

private theorem negBound {p : Formula} {b : Nat} (hp : p.bound ≤ b) :
    (neg p).bound ≤ b := hp

private theorem impBound {p q : Formula} {b : Nat}
    (hp : p.bound ≤ b) (hq : q.bound ≤ b) : (imp p q).bound ≤ b := by
  change max p.bound q.bound ≤ b
  omega

private theorem conjBound {p q : Formula} {b : Nat}
    (hp : p.bound ≤ b) (hq : q.bound ≤ b) : (conj p q).bound ≤ b :=
  negBound (impBound hp (negBound hq))

private theorem iffBound {p q : Formula} {b : Nat}
    (hp : p.bound ≤ b) (hq : q.bound ≤ b) : (iff p q).bound ≤ b :=
  conjBound (impBound hp hq) (impBound hq hp)

private theorem allBound {p : Formula} {i b : Nat}
    (hi : i < b) (hp : p.bound ≤ b) : (all i p).bound ≤ b := by
  change max (i+1) p.bound ≤ b
  omega

private theorem exBound {p : Formula} {i b : Nat}
    (hi : i < b) (hp : p.bound ≤ b) : (ex i p).bound ≤ b :=
  negBound (allBound hi (negBound hp))

/-- Literal substitution stays within any common bound on both name sets. -/
theorem changeBound (p : Formula) (x y b : Nat)
    (hp : p.bound ≤ b) (hy : y < b) : (p.change x y).bound ≤ b := by
  induction p with
  | eq i j | mem i j =>
    simp only [Formula.bound] at hp
    by_cases hi : i = x <;> by_cases hj : j = x <;>
      simp only [Formula.change,hi,hj,↓reduceIte,Formula.bound] <;> omega
  | neg p ih => exact ih hp
  | imp p q ih jh =>
    have hpq : max p.bound q.bound ≤ b := hp
    exact impBound (ih (by omega)) (jh (by omega))
  | all i p ih =>
    have h : max (i+1) p.bound ≤ b := hp
    by_cases hi : i = x
    · simpa only [Formula.change,if_pos hi] using hp
    · change (all i (if i = x then p else p.change x y)).bound ≤ b
      rw [if_neg hi]
      exact allBound (by omega) (ih (by omega))

private theorem naturalSmall :
    ∀ i : Fin 8, (OperationSyntax.natural i.val).bound ≤ 16 := by
  decide

theorem naturalBound (i : Nat) :
    (OperationSyntax.natural i).bound ≤ i+16 := by
  by_cases small : i < 8
  · exact Nat.le_trans (naturalSmall ⟨i,small⟩) (by omega)
  · have literal : OperationSyntax.natural i =
        LTF.C.Statement.inductiveAtZero.change 0 i :=
      LTF.UD1.GraphNat.literal (⟨i,Nat.lt_succ_self i⟩ : Fin (i+1)) (by
        change 8 ≤ i
        omega)
    rw [literal]
    have fixed : LTF.C.Statement.inductiveAtZero.bound = 8 := by decide
    exact changeBound _ 0 i (i+16) (by rw [fixed]; omega) (by omega)

theorem zeroBound (i : Nat) :
    (OperationSyntax.numeral 0 i).bound ≤ i+10 := by
  by_cases seven : i = 7 <;>
    simp [OperationSyntax.numeral,B.nm,B.emptyAt,seven,fromB,Formula.bound] <;> omega

theorem successorBound (i j : Nat) :
    (OperationSyntax.successor i j).bound ≤ i+j+10 := by
  by_cases seven : i = 7 ∨ j = 7 <;>
    simp [OperationSyntax.successor,B.succAt,seven,B.ZFHelpers.iffF,
      B.ZFHelpers.andF,B.ZFHelpers.orF,fromB,Formula.bound] <;> omega

theorem oneBound (i : Nat) :
    (OperationSyntax.numeral 1 i).bound ≤ i+12 := by
  change (neg (all (1-i) (imp (OperationSyntax.numeral 0 (1-i))
    (neg (OperationSyntax.successor (1-i) i))))).bound ≤ i+12
  apply negBound
  apply allBound (i := 1-i) (b := i+12) (by omega)
  apply impBound
  · exact Nat.le_trans (zeroBound (1-i)) (by omega)
  · exact negBound (Nat.le_trans (successorBound (1-i) i) (by omega))

private theorem leBound {x y b : Nat} (hx : x < b) (hy : y < b) :
    (LTF.U1.Arithmetic.le x y).bound ≤ b :=
  impBound (negBound (memBound hx hy)) (eqBound hx hy)

private theorem doubletonBound (m w x y b : Nat)
    (hm : m < b) (hw : w < b) (hx : x < b) (hy : y < b) :
    (LTF.UD1.GraphForm.db m w x y).bound ≤ b :=
  allBound hm (iffBound (memBound hm hw)
    (impBound (negBound (eqBound hm hx)) (eqBound hm hy)))

private theorem orderedBound (m w x y b : Nat)
    (hm : m+2 < b) (hw : w < b) (hx : x < b) (hy : y < b) :
    (LTF.UD1.GraphForm.op m w x y).bound ≤ b := by
  apply exBound (by omega)
  apply exBound (by omega)
  apply conjBound
  · exact doubletonBound (m+2) m x x b hm (by omega) hx hx
  · apply conjBound
    · exact doubletonBound (m+2) (m+1) x y b hm (by omega) hx hy
    · exact doubletonBound (m+2) w m (m+1) b hm hw (by omega) (by omega)

private theorem entryBound (m f i a b : Nat)
    (hm : m+3 < b) (hf : f < b) (hi : i < b) (ha : a < b) :
    (OperationSyntax.entry m f i a).bound ≤ b := by
  apply exBound (by omega)
  apply conjBound
  · exact memBound (by omega) hf
  · exact orderedBound (m+1) m i a b (by omega) (by omega) hi ha

private theorem pairsBound (m f y b : Nat)
    (hm : m+18 ≤ b) (hf : f < b) (hy : y < b) :
    (OperationSyntax.pairs m f y).bound ≤ b := by
  apply allBound (by omega)
  apply impBound
  · exact memBound (by omega) hf
  · apply exBound (by omega)
    apply exBound (by omega)
    apply conjBound
    · exact leBound (by omega) hy
    · apply conjBound
      · exact Nat.le_trans (naturalBound (m+2)) (by omega)
      · exact orderedBound (m+3) m (m+1) (m+2) b
          (by omega) (by omega) (by omega) (by omega)

private theorem totalBound (m f y b : Nat)
    (hm : m+6 < b) (hf : f < b) (hy : y < b) :
    (OperationSyntax.totalAt m f y).bound ≤ b := by
  apply allBound (by omega)
  apply impBound
  · exact leBound (by omega) hy
  · apply exBound (by omega)
    apply conjBound
    · exact entryBound (m+2) f m (m+1) b (by omega) hf (by omega) (by omega)
    · apply allBound (by omega)
      apply impBound
      · exact entryBound (m+3) f m (m+2) b (by omega) hf (by omega) (by omega)
      · exact eqBound (by omega) (by omega)

private theorem initialBound (m f b : Nat) (p : Formula)
    (hm : m+10 ≤ b) (hf : f < b) (hp : p.bound ≤ b) :
    (OperationSyntax.initial m f p).bound ≤ b := by
  apply exBound (by omega)
  apply exBound (by omega)
  apply conjBound
  · exact Nat.le_trans (zeroBound m) hm
  · apply conjBound
    · exact entryBound (m+2) f m (m+1) b (by omega) hf (by omega) (by omega)
    · exact hp

private theorem stepsBound (m f y b : Nat) (p : Formula)
    (hm : 2*m+12 ≤ b) (hf : f < b) (hy : y < b) (hp : p.bound ≤ b) :
    (OperationSyntax.steps m f y p).bound ≤ b := by
  apply allBound (by omega)
  apply impBound
  · exact memBound (by omega) hy
  · apply allBound (by omega)
    apply impBound
    · exact Nat.le_trans (successorBound m (m+1)) (by omega)
    · apply allBound (by omega)
      apply impBound
      · exact entryBound (m+3) f m (m+2) b (by omega) hf (by omega) (by omega)
      · apply allBound (by omega)
        apply impBound
        · exact entryBound (m+4) f (m+1) (m+3) b (by omega) hf (by omega) (by omega)
        · exact hp

private theorem graphBound (m x y z b : Nat) (base step : Formula)
    (hx : x < m) (hy : y < m) (hz : z < m) (room : 2*m+40 ≤ b)
    (hb : base.bound ≤ b) (hs : step.bound ≤ b) :
    (OperationSyntax.graph m x y z base step).bound ≤ b := by
  apply conjBound
  · exact Nat.le_trans (naturalBound x) (by omega)
  · apply conjBound
    · exact Nat.le_trans (naturalBound y) (by omega)
    · apply exBound (by omega)
      apply conjBound
      · exact pairsBound (m+1) m y b (by omega) (by omega) (by omega)
      · apply conjBound
        · exact totalBound (m+1) m y b (by omega) (by omega) (by omega)
        · apply conjBound
          · exact initialBound (m+1) m b base (by omega) (by omega) hb
          · apply conjBound
            · exact stepsBound (m+1) m y b step (by omega) (by omega) (by omega) hs
            · exact entryBound (m+1) m y z b (by omega) (by omega) (by omega) (by omega)

private theorem additionBound (m x y z : Nat)
    (hx : x < m) (hy : y < m) (hz : z < m) :
    (OperationSyntax.addition m x y z).bound ≤ 2*m+40 := by
  apply graphBound m x y z (2*m+40) _ _ hx hy hz (Nat.le_refl _)
  · exact eqBound (by omega) (by omega)
  · exact Nat.le_trans (successorBound (m+3) (m+4)) (by omega)

private theorem multiplicationBound (m x y z : Nat)
    (hx : x < m) (hy : y < m) (hz : z < m) :
    (OperationSyntax.multiplication m x y z).bound ≤ 2*m+50 := by
  apply graphBound m x y z (2*m+50) _ _ hx hy hz (by omega)
  · exact Nat.le_trans (zeroBound (m+2)) (by omega)
  · exact Nat.le_trans
      (additionBound (m+5) (m+3) x (m+4) (by omega) (by omega) (by omega)) (by omega)

private theorem exponentiationBound (m x y z : Nat)
    (hx : x < m) (hy : y < m) (hz : z < m) :
    (OperationSyntax.exponentiation m x y z).bound ≤ 2*m+60 := by
  apply graphBound m x y z (2*m+60) _ _ hx hy hz (by omega)
  · exact Nat.le_trans (oneBound (m+2)) (by omega)
  · exact Nat.le_trans
      (multiplicationBound (m+5) (m+3) x (m+4) (by omega) (by omega) (by omega)) (by omega)

/-- A bound for all free and bound names, including the actual CA natural templates. -/
theorem formalBound (k : Operations.Kind) (z : Nat) :
    (Primitive.formal k z).bound ≤ 2*z+66 := by
  cases k with
  | plus =>
    have shape : Primitive.formal .plus z = OperationSyntax.addition (z+3) (z+1) (z+2) z :=
      OperationSyntax.additionEq (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩
    rw [shape]
    exact Nat.le_trans (additionBound (z+3) (z+1) (z+2) z
      (by omega) (by omega) (by omega)) (by omega)
  | times =>
    have shape : Primitive.formal .times z = OperationSyntax.multiplication (z+3) (z+1) (z+2) z :=
      OperationSyntax.multiplicationEq (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩
    rw [shape]
    exact Nat.le_trans (multiplicationBound (z+3) (z+1) (z+2) z
      (by omega) (by omega) (by omega)) (by omega)
  | power =>
    have shape : Primitive.formal .power z = OperationSyntax.exponentiation (z+3) (z+1) (z+2) z :=
      OperationSyntax.exponentiationEq (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩
    rw [shape]
    exact Nat.le_trans (exponentiationBound (z+3) (z+1) (z+2) z
      (by omega) (by omega) (by omega)) (by omega)

#print axioms changeBound
#print axioms formalBound
end LTF.EXPORT.Shared.PrimitiveBounds

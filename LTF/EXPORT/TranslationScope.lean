import LTF.EXPORT.TranslationQuote

/-! Free-name certificates for the finite graph templates. A bound
name may coincide with the tested name; that case is closed at its
binder, rather than requiring any global bound on numeral length. -/
namespace LTF.EXPORT.Translation.Scope
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.FromTape
open LTF.B.FromTape.Translate (Graph)
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

private def Avoids (v : Nat) (p : GraphTemplate.Z) := ∀ i, (p i).free v = false

private theorem eqT {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    Avoids v (GraphTemplate.eqZ x y) := by
  intro i
  simp [GraphTemplate.eqZ,Fm.free,hx,hy,Ne.symm hx,Ne.symm hy]

private theorem memT {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    Avoids v (GraphTemplate.memZ x y) := by
  intro i
  simp [GraphTemplate.memZ,Fm.free,hx,hy,Ne.symm hx,Ne.symm hy]

private theorem negT {v : Nat} {p : GraphTemplate.Z} (h : Avoids v p) :
    Avoids v (GraphTemplate.notZ p) := h

private theorem impT {v : Nat} {p q : GraphTemplate.Z}
    (h : Avoids v p) (j : Avoids v q) :
    Avoids v (GraphTemplate.joinZ Fm.imp p q) := by
  intro i
  simp only [GraphTemplate.joinZ,Fm.free,h i,j i,Bool.false_or]

private theorem andT {v : Nat} {p q : GraphTemplate.Z}
    (h : Avoids v p) (j : Avoids v q) :
    Avoids v (GraphTemplate.joinZ B.ZFHelpers.andF p q) :=
  negT (impT h (negT j))

private theorem orT {v : Nat} {p q : GraphTemplate.Z}
    (h : Avoids v p) (j : Avoids v q) :
    Avoids v (GraphTemplate.joinZ B.ZFHelpers.orF p q) :=
  impT (negT h) j

private theorem iffT {v : Nat} {p q : GraphTemplate.Z}
    (h : Avoids v p) (j : Avoids v q) :
    Avoids v (GraphTemplate.joinZ B.ZFHelpers.iffF p q) :=
  andT (impT h j) (impT j h)

private theorem allT {v : Nat} {p : Nat → GraphTemplate.Z}
    (h : ∀ x, x ≠ v → Avoids v (p x)) : Avoids v (GraphTemplate.allZ p) := by
  intro i
  by_cases hi : i = v
  · subst i
    simp [GraphTemplate.allZ,Fm.free]
  · simpa [GraphTemplate.allZ,Fm.free,hi,Ne.symm hi] using h i hi (i+1)

private theorem exT {v : Nat} {p : Nat → GraphTemplate.Z}
    (h : ∀ x, x ≠ v → Avoids v (p x)) : Avoids v (GraphTemplate.exZ p) :=
  negT (allT fun x hx => negT (h x hx))

private theorem e2T {v : Nat} {p : Nat → Nat → GraphTemplate.Z}
    (h : ∀ x, x ≠ v → ∀ y, y ≠ v → Avoids v (p x y)) :
    Avoids v (GraphTemplate.ex₂ p) :=
  exT fun x hx => exT (h x hx)

private theorem e3T {v : Nat} {p : Nat → Nat → Nat → GraphTemplate.Z}
    (h : ∀ x, x ≠ v → ∀ y, y ≠ v → ∀ z, z ≠ v → Avoids v (p x y z)) :
    Avoids v (GraphTemplate.ex₃ p) :=
  exT fun x hx => e2T (h x hx)

private theorem onT {v a : Nat} {p : Nat → GraphTemplate.Z}
    (ha : a ≠ v) (h : ∀ x, x ≠ v → Avoids v (p x)) :
    Avoids v (GraphTemplate.onSet a p) :=
  allT fun x hx => impT (memT hx ha) (h x hx)

private theorem inT {v a : Nat} {p : Nat → GraphTemplate.Z}
    (ha : a ≠ v) (h : ∀ x, x ≠ v → Avoids v (p x)) :
    Avoids v (GraphTemplate.inSet a p) :=
  exT fun x hx => andT (memT hx ha) (h x hx)

private theorem emptyT {v x : Nat} (hx : x ≠ v) :
    Avoids v (GraphTemplate.emptyZ x) :=
  allT fun y hy => negT (memT hy hx)

private theorem succT {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    Avoids v (GraphTemplate.succZ x y) :=
  allT fun z hz => iffT (memT hz hy) (orT (memT hz hx) (eqT hz hx))

private theorem pairT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.pairZ x y z) :=
  allT fun a ha => iffT (memT ha hx) (orT (eqT ha hy) (eqT ha hz))

private theorem orderedT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.ordered x y z) :=
  e2T fun a ha b hb => andT (pairT ha hy hy)
    (andT (pairT hb hy hz) (pairT hx ha hb))

private theorem atT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.atZ x y z) :=
  inT hx fun a ha => orderedT ha hy hz

private theorem functionT {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    Avoids v (GraphTemplate.functionOn x y) :=
  andT
    (onT hx fun a ha => inT hy fun b hb => exT fun c hc => orderedT ha hb hc)
    (onT hy fun a ha => exT fun b hb => andT (atT hx ha hb)
      (allT fun c hc => impT (atT hx ha hc) (eqT hb hc)))

private theorem inductiveT {v x : Nat} (hx : x ≠ v) :
    Avoids v (GraphTemplate.inductiveSet x) :=
  andT (inT hx fun a ha => emptyT ha)
    (onT hx fun a ha => inT hx fun b hb => succT ha hb)

private theorem natT {v x : Nat} (hx : x ≠ v) :
    Avoids v (GraphTemplate.natZ x) :=
  allT fun a ha => impT (inductiveT ha) (memT hx ha)

private theorem iterateT {v y z : Nat}
    {base : Nat → GraphTemplate.Z} {step : Nat → Nat → GraphTemplate.Z}
    (hb : ∀ a, a ≠ v → Avoids v (base a))
    (hs : ∀ a, a ≠ v → ∀ b, b ≠ v → Avoids v (step a b))
    (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.iterateZ base step y z) :=
  e3T fun d hd f hf o ho =>
    andT (succT hy hd) (andT (functionT hf hd)
    (andT (emptyT ho)
    (andT (exT fun b hb' => andT (hb b hb') (atT hf ho hb'))
    (andT (atT hf hy hz)
      (onT hy fun a ha => e3T fun j hj u hu w hw =>
        andT (succT ha hj) (andT (atT hf ha hu)
          (andT (atT hf hj hw) (hs u hu w hw))))))))

private theorem addT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.addZ x y z) :=
  iterateT (fun a ha => eqT hx ha) (fun a ha b hb => succT ha hb) hy hz

private theorem mulT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.mulZ x y z) :=
  iterateT (fun a ha => emptyT ha) (fun a ha b hb => addT ha hx hb) hy hz

private theorem powT {v x y z : Nat} (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Avoids v (GraphTemplate.powZ x y z) :=
  iterateT (fun b hb => exT fun o ho => andT (emptyT ho) (succT ho hb))
    (fun a ha b hb => mulT ha hx hb) hy hz

theorem emptyFree (x i v : Nat) (hx : x ≠ v) : (GraphTemplate.emptyZ x i).free v = false :=
  emptyT hx i

theorem successorFree (x y i v : Nat) (hx : x ≠ v) (hy : y ≠ v) :
    (GraphTemplate.succZ x y i).free v = false :=
  succT hx hy i

theorem naturalFree (x i v : Nat) (hx : x ≠ v) :
    (GraphTemplate.natZ x i).free v = false :=
  natT hx i

theorem additionFree (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    (GraphTemplate.addZ x y z i).free v = false :=
  addT hx hy hz i

theorem multiplicationFree (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    (GraphTemplate.mulZ x y z i).free v = false :=
  mulT hx hy hz i

theorem exponentiationFree (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    (GraphTemplate.powZ x y z i).free v = false :=
  powT hx hy hz i

theorem naturalAbsent (x i v : Nat) (hx : x ≠ v) :
    Absent (Graph.natZ (num x) (num i) : M) (num v) := by
  rw [← Quote.natural]
  exact literalAbsentAt _ v (naturalFree x i v hx)

theorem additionAbsent (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Absent (Graph.addZ (num x) (num y) (num z) (num i) : M) (num v) := by
  rw [← Quote.addition]
  exact literalAbsentAt _ v (additionFree x y z i v hx hy hz)

theorem multiplicationAbsent (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Absent (Graph.mulZ (num x) (num y) (num z) (num i) : M) (num v) := by
  rw [← Quote.multiplication]
  exact literalAbsentAt _ v (multiplicationFree x y z i v hx hy hz)

theorem exponentiationAbsent (x y z i v : Nat) (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) :
    Absent (Graph.powZ (num x) (num y) (num z) (num i) : M) (num v) := by
  rw [← Quote.exponentiation]
  exact literalAbsentAt _ v (exponentiationFree x y z i v hx hy hz)

end LTF.EXPORT.Translation.Scope

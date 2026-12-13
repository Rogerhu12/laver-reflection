import LTF.B.FromTape.GraphSlots

/-! Compositional evaluation of the fixed three-slot formulas.
Keeping the recursive graph as a parameter at the iteration step
avoids evaluating the code of any concrete arithmetic formula. -/
namespace LTF.B.FromTape.GraphTemplate
open LTF.A.Model
variable {M : Type} [Ops M] {ρ : Nat → M} {i x y z : Nat}

private def Advances (ρ : Nat → M) := ∀ i, 3 ≤ i → ρ (i+1) = S (ρ i)

private def Eval (ρ : Nat → M) (i : Nat) (p : Z) (q : Translate.Graph.Z M) :=
  layered i (p i) = true ∧ render ρ (p i) = q (ρ i)

private theorem eqn (hx : x < i) (hy : y < i) :
    Eval ρ i (eqZ x y) (Translate.Graph.eqZ (ρ x) (ρ y)) :=
  ⟨by simp [eqZ,layered,hx,hy], rfl⟩

private theorem mem (hx : x < i) (hy : y < i) :
    Eval ρ i (memZ x y) (Translate.Graph.memZ (ρ x) (ρ y)) :=
  ⟨by simp [memZ,layered,hx,hy], rfl⟩

section
variable {p q : Z} {r s : Translate.Graph.Z M}

private theorem neg (h : Eval ρ i p r) :
    Eval ρ i (notZ p) (Translate.Graph.notZ r) :=
  ⟨h.1, congrArg Source.negS h.2⟩

private theorem imp (h : Eval ρ i p r) (g : Eval ρ i q s) :
    Eval ρ i (joinZ Fm.imp p q) (Translate.Graph.joinZ Source.impS r s) := by
  constructor
  · change (layered i (p i) && layered i (q i)) = true
    exact Bool.and_eq_true_iff.mpr ⟨h.1,g.1⟩
  · change Source.impS (render ρ (p i)) (render ρ (q i)) = Source.impS (r (ρ i)) (s (ρ i))
    rw [h.2,g.2]

private theorem conj (h : Eval ρ i p r) (g : Eval ρ i q s) :
    Eval ρ i (joinZ ZFHelpers.andF p q) (Translate.Graph.joinZ Source.andS r s) :=
  neg (imp h (neg g))

private theorem disj (h : Eval ρ i p r) (g : Eval ρ i q s) :
    Eval ρ i (joinZ ZFHelpers.orF p q) (Translate.Graph.joinZ Source.orS r s) :=
  imp (neg h) g

private theorem equiv (h : Eval ρ i p r) (g : Eval ρ i q s) :
    Eval ρ i (joinZ ZFHelpers.iffF p q) (Translate.Graph.joinZ Source.iffS r s) :=
  conj (imp h g) (imp g h)
end

section
variable {p : Nat → Z} {q : M → Translate.Graph.Z M}

private theorem bindEval (step : Advances ρ) (hi : 3 ≤ i)
    (h : Eval ρ (i+1) (p i) (q (ρ i))) :
    Eval ρ i (allZ p) (Translate.Graph.allZ q) := by
  constructor
  · change (decide (i = i) && layered (i+1) (p i (i+1))) = true
    exact Bool.and_eq_true_iff.mpr ⟨by simp,h.1⟩
  · change Source.allS (ρ i) (render ρ (p i (i+1))) = Source.allS (ρ i) (q (ρ i) (S (ρ i)))
    rw [h.2, step i hi]

private theorem witness (step : Advances ρ) (hi : 3 ≤ i)
    (h : Eval ρ (i+1) (p i) (q (ρ i))) :
    Eval ρ i (exZ p) (Translate.Graph.exZ q) :=
  neg (bindEval (p := fun n => notZ (p n)) (q := fun m => Translate.Graph.notZ (q m)) step hi (neg h))

private theorem onSetEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i)
    (h : Eval ρ (i+1) (p i) (q (ρ i))) :
    Eval ρ i (onSet x p) (Translate.Graph.onSet (ρ x) q) := by
  unfold onSet Translate.Graph.onSet
  apply bindEval step hi
  exact imp (mem (Nat.lt_succ_self i) (Nat.lt_succ_of_lt hx)) h

private theorem inSetEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i)
    (h : Eval ρ (i+1) (p i) (q (ρ i))) :
    Eval ρ i (inSet x p) (Translate.Graph.inSet (ρ x) q) := by
  unfold inSet Translate.Graph.inSet
  apply witness step hi
  exact conj (mem (Nat.lt_succ_self i) (Nat.lt_succ_of_lt hx)) h
end

private theorem emptyEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) :
    Eval ρ i (emptyZ x) (Translate.Graph.emptyZ (ρ x)) := by
  unfold emptyZ Translate.Graph.emptyZ
  apply bindEval step hi
  apply neg
  apply mem <;> omega

private theorem succEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) (hy : y < i) :
    Eval ρ i (succZ x y) (Translate.Graph.succZ (ρ x) (ρ y)) := by
  unfold succZ Translate.Graph.succZ
  apply bindEval step hi
  apply equiv
  · apply mem <;> omega
  apply disj
  · apply mem <;> omega
  apply eqn <;> omega

private theorem pairEval (step : Advances ρ) (hi : 3 ≤ i) (hz : z < i) (hx : x < i) (hy : y < i) :
    Eval ρ i (pairZ z x y) (Translate.Graph.pairZ (ρ z) (ρ x) (ρ y)) := by
  unfold pairZ Translate.Graph.pairZ
  apply bindEval step hi
  apply equiv
  · apply mem <;> omega
  apply disj <;> apply eqn <;> omega

private theorem orderedEval (step : Advances ρ) (hi : 3 ≤ i) (hz : z < i) (hx : x < i) (hy : y < i) :
    Eval ρ i (ordered z x y) (Translate.Graph.ordered (ρ z) (ρ x) (ρ y)) := by
  unfold ordered Translate.Graph.ordered ex₂ Translate.Graph.ex₂
  apply witness step hi
  apply witness step
  · omega
  apply conj
  · apply pairEval step <;> omega
  apply conj <;> apply pairEval step <;> omega

private theorem atEval (step : Advances ρ) (hi : 3 ≤ i) (hz : z < i) (hx : x < i) (hy : y < i) :
    Eval ρ i (atZ z x y) (Translate.Graph.atZ (ρ z) (ρ x) (ρ y)) := by
  unfold atZ Translate.Graph.atZ
  apply inSetEval step hi hz
  apply orderedEval step <;> omega

private theorem functionEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) (hy : y < i) :
    Eval ρ i (functionOn x y) (Translate.Graph.functionOn (ρ x) (ρ y)) := by
  unfold functionOn Translate.Graph.functionOn
  apply conj
  · apply onSetEval step hi hx
    apply inSetEval step
    · omega
    · omega
    apply witness step
    · omega
    apply orderedEval step <;> omega
  apply onSetEval step hi hy
  apply witness step
  · omega
  apply conj
  · apply atEval step <;> omega
  apply bindEval step
  · omega
  apply imp
  · apply atEval step <;> omega
  apply eqn <;> omega

private theorem iteration {b : Nat → Z} {n : Nat → Nat → Z}
    {B : M → Translate.Graph.Z M} {N : M → M → Translate.Graph.Z M}
    (step : Advances ρ) (hi : 3 ≤ i) (hy : y < i) (hz : z < i)
    (hb : Eval ρ (i+4) (b (i+3)) (B (ρ (i+3))))
    (hn : Eval ρ (i+7) (n (i+5) (i+6)) (N (ρ (i+5)) (ρ (i+6)))) :
    Eval ρ i (iterateZ b n y z) (Translate.Graph.iterateZ B N (ρ y) (ρ z)) := by
  unfold iterateZ Translate.Graph.iterateZ ex₃ Translate.Graph.ex₃ ex₂ Translate.Graph.ex₂
  apply witness step hi
  apply witness step
  · omega
  apply witness step
  · omega
  apply conj
  · apply succEval step <;> omega
  apply conj
  · apply functionEval step <;> omega
  apply conj
  · apply emptyEval step <;> omega
  apply conj
  · apply witness step
    · omega
    apply conj
    · exact hb
    apply atEval step <;> omega
  apply conj
  · apply atEval step <;> omega
  apply onSetEval step
  · omega
  · omega
  apply witness step
  · omega
  apply witness step
  · omega
  apply witness step
  · omega
  apply conj
  · apply succEval step <;> omega
  apply conj
  · apply atEval step <;> omega
  apply conj
  · apply atEval step <;> omega
  exact hn

private theorem addEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) (hy : y < i) (hz : z < i) :
    Eval ρ i (addZ x y z) (Translate.Graph.addZ (ρ x) (ρ y) (ρ z)) := by
  unfold addZ Translate.Graph.addZ
  apply iteration step hi hy hz
  · apply eqn <;> omega
  apply succEval step <;> omega

private theorem mulEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) (hy : y < i) (hz : z < i) :
    Eval ρ i (mulZ x y z) (Translate.Graph.mulZ (ρ x) (ρ y) (ρ z)) := by
  unfold mulZ Translate.Graph.mulZ
  apply iteration step hi hy hz
  · apply emptyEval step <;> omega
  apply addEval step <;> omega

private theorem powEval (step : Advances ρ) (hi : 3 ≤ i) (hx : x < i) (hy : y < i) (hz : z < i) :
    Eval ρ i (powZ x y z) (Translate.Graph.powZ (ρ x) (ρ y) (ρ z)) := by
  unfold powZ Translate.Graph.powZ
  apply iteration step hi hy hz
  · apply witness step
    · omega
    apply conj
    · apply emptyEval step <;> omega
    apply succEval step <;> omega
  apply mulEval step <;> omega

private theorem increment (x y z a : M) : Advances (levels x y z a) := by
  intro i hi
  match (generalizing := true) i with
  | 0 | 1 | 2 => omega
  | n+3 => rfl

private theorem bundle {p : Z} {op : M → M → M → M → M}
    (h : ∀ ρ, Advances ρ → Eval ρ 3 p (op (ρ 0) (ρ 1) (ρ 2))) :
    Represents op (p 3) :=
  ⟨(h _ (increment (num 0 : M) (num 1) (num 2) (num 3))).1,
    fun x y z a => (h _ (increment x y z a)).2⟩

theorem add : Represents (Translate.Graph.addZ (M := M)) plus :=
  bundle (op := Translate.Graph.addZ) (p := addZ 0 1 2) fun _ h =>
    addEval h (by decide : 3 ≤ 3) (by decide : 0 < 3) (by decide : 1 < 3) (by decide : 2 < 3)

theorem mul : Represents (Translate.Graph.mulZ (M := M)) times :=
  bundle (op := Translate.Graph.mulZ) (p := mulZ 0 1 2) fun _ h =>
    mulEval h (by decide : 3 ≤ 3) (by decide : 0 < 3) (by decide : 1 < 3) (by decide : 2 < 3)

theorem pow : Represents (Translate.Graph.powZ (M := M)) power :=
  bundle (op := Translate.Graph.powZ) (p := powZ 0 1 2) fun _ h =>
    powEval h (by decide : 3 ≤ 3) (by decide : 0 < 3) (by decide : 1 < 3) (by decide : 2 < 3)

#check pow
#print axioms pow
end LTF.B.FromTape.GraphTemplate

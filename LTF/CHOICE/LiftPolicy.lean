import LTF.CHOICE.Scope
import LTF.CHOICE.LiftDiagram

/-! A local prescription for the names and comparisons used at a
stage. A rule is allowed to read that stage's previous result, but not
the rest of the history. Its bound concerns one ground history only. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

def Same (r : X → X → Prop) (i f g : X) :=
  ∀ a, Reads r f i a ↔ Reads r g i a

def Four (r : X → X → Prop) (R : X → X → X → X → Prop) :=
  ∀ {Δ : Type} [Scope X Δ] {f i x y : Δ → X}, SlotVar id f → SlotVar id i → SlotVar id x → SlotVar id y →
    TypedPure r id (fun e => R (f e) (i e) (x e) (y e))

structure Policy (P : Poset r) where
  tail : X
  direct : X
  names : X → X → X → Prop
  compare : X → X → X → X → Prop
  pureNames : Formula₃ r names
  pureCompare : Four r compare
  localNames : ∀ {i f g}, Same r i f g → ∀ n, names f i n ↔ names g i n
  localCompare : ∀ {i f g}, Same r i f g → ∀ x y, compare f i x y ↔ compare g i x y
  bound : ∀ f, ∃ u, ∀ i n, r i tail → names f i n → r n u

variable (D : Policy P)

def Policy.Good (i f x : X) :=
  (∃ p, r p P.base ∧ Ladder.Extra r p D.tail x) ∧
  (∀ b, r b D.direct → Ladder.Bounded r D.tail x b) ∧
  ∀ j n, r j D.tail → Reads r x j n → r j i ∧ D.names f j n

def Policy.Le (i f x y : X) :=
  (∃ p q, r p P.base ∧ r q P.base ∧ Ladder.Extra r p D.tail x ∧
    Ladder.Extra r q D.tail y ∧ Reads r P.graph p q) ∧
  ∀ j, r j D.tail → r j i → D.compare f j x y

theorem Policy.goodFormula : Formula₃ r D.Good := by
  intro Δ instScope i f x hi hf hx
  unfold Good
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (.mem .top (.param P.base)) (Stock.extraFormula r D.tail .top (.wk hx))
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.param D.direct)) (Stock.boundedFormula r D.tail (.wk hx) .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.mem (.wk .top) (.param D.tail))
    (.imp (TypedPure.reads (.wk (.wk hx)) (.wk .top) .top)
      (.both (.mem (.wk .top) (.wk (.wk hi))) (D.pureNames (.wk (.wk hf)) (.wk .top) .top)))

theorem Policy.leFormula : Four r D.Le := by
  intro Δ instScope i f x y hi hf hx hy
  unfold Le
  apply TypedPure.both
  · apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param P.base)) (.both (.mem .top (.param P.base))
      (.both (Stock.extraFormula r D.tail (.wk .top) (.wk (.wk hx)))
        (.both (Stock.extraFormula r D.tail .top (.wk (.wk hy)))
          (TypedPure.reads (.param P.graph) (.wk .top) .top))))
  apply TypedPure.all
  exact .imp (.mem .top (.param D.tail)) (.imp (.mem .top (.wk hi))
    (D.pureCompare (.wk hf) .top (.wk hx) (.wk hy)))

theorem Policy.goodCongr (s : Recursion.SameAt r i f g) (x : X) :
    D.Good i f x ↔ D.Good i g x := by
  unfold Good
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h j n u m => ⟨(h j n u m).1,
      (D.localNames (s j (h j n u m).1) n).mp (h j n u m).2⟩,
    fun h j n u m => ⟨(h j n u m).1,
      (D.localNames (s j (h j n u m).1) n).mpr (h j n u m).2⟩⟩

theorem Policy.leCongr (s : Recursion.SameAt r i f g) (x y : X) :
    D.Le i f x y ↔ D.Le i g x y :=
  and_congr_right fun _ => ⟨fun h j u m => (D.localCompare (s j m) x y).mp (h j u m),
    fun h j u m => (D.localCompare (s j m) x y).mpr (h j u m)⟩

#print axioms Policy.goodFormula
end LTF.CHOICE.Lift.Iteration

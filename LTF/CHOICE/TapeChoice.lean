import LTF.B.FromTape.Source
import LTF.Transfer.Interface

/-! Stability of the one additional closed formula, keeping the
function predicate opaque through the shared stability lemma. -/
namespace LTF.B.FromTape.Source.Choice
open LTF.A.Model
open LaverReflection hiding equal member negS impS allS andS orS iffS exS eqn arr

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

private theorem incStable {i : T} (a : Stable i) : Stable (inc i) := by
  intro M inst n e
  exact congrArg S (a M e)

private theorem eqn {x y : T} (a : Stable x) (b : Stable y) : Template (eqZ x y) := by
  intro _ _ M inst n e
  exact congr2 equal (a M e) (b M e)

private theorem mem {x y : T} (a : Stable x) (b : Stable y) : Template (memZ x y) := by
  intro _ _ M inst n e
  exact congr2 member (a M e) (b M e)

private theorem neg {p : Z} (a : Template p) : Template (notZ p) := by
  intro i hi M inst n e
  exact congrArg negS (a i hi M e)

private theorem conj {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.andS p q) := by
  intro i hi M inst n e
  exact congr2 andS (a i hi M e) (b i hi M e)

private theorem disj {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.orS p q) := by
  intro i hi M inst n e
  exact congr2 orS (a i hi M e) (b i hi M e)

private theorem arr {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.impS p q) := by
  intro i hi M inst n e
  exact congr2 impS (a i hi M e) (b i hi M e)

private theorem equiv {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.iffS p q) := by
  intro i hi M inst n e
  exact congr2 iffS (a i hi M e) (b i hi M e)

private theorem univ {p : T → Z} (a : ∀ x, Stable x → Template (p x)) : Template (allZ p) := by
  intro i hi M inst n e
  exact congr2 allS (hi M e) (a i hi _ (incStable hi) M e)

private theorem exist {p : T → Z} (a : ∀ x, Stable x → Template (p x)) : Template (exZ p) := by
  intro i hi M inst n e
  exact congr2 exS (hi M e) (a i hi _ (incStable hi) M e)

private theorem e2 {p : T → T → Z} (a : ∀ x, Stable x → ∀ y, Stable y → Template (p x y)) :
    Template (ex₂ p) :=
  exist fun x h => exist (a x h)

private theorem onS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (onSet a p) :=
  univ fun x X => arr (mem X A) (h x X)

private theorem inS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (inSet a p) :=
  exist fun x X => conj (mem X A) (h x X)

private theorem empty {a : T} (A : Stable a) : Template (emptyZ a) :=
  univ fun _ X => neg (mem X A)

private theorem pr {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (pairZ p x y) :=
  univ fun _ Zt => equiv (mem Zt P) (disj (eqn Zt X) (eqn Zt Y))

private theorem op {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (ordered p x y) :=
  e2 fun _ U _ V => conj (pr U X X) (conj (pr V X Y) (pr P U V))

private theorem entry {f x y : T} (F : Stable f) (X : Stable x) (Y : Stable y) :
    Template (atZ f x y) :=
  inS F fun _ P => op P X Y


theorem stable : Template LTF.Transfer.choiceZ :=
  univ fun _ A => arr (onS A fun _ X => neg (empty X))
    (exist fun _ F => conj (Stability.func F A)
      (onS A fun _ X => inS X fun _ Y => entry F X Y))

#print axioms stable
end LTF.B.FromTape.Source.Choice

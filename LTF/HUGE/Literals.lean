import LTF.HUGE.Theory
import LTF.B.FromTape.SourceStable

/-! The fixed pure-set bodies are closed at any arithmetic depth.
Read them by their constructors without unfolding the numeral codes. -/
namespace LTF.HUGE.Literals
open LTF.A.Model
open LaverReflection hiding equal member negS impS allS andS orS iffS exS eqn arr
open LTF.B.FromTape.Source
open LTF.B.FromTape.Source.Stability (func map natural)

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

private theorem u2 {p : T → T → Z} (a : ∀ x, Stable x → ∀ y, Stable y → Template (p x y)) :
    Template (all₂ p) :=
  univ fun x h => univ (a x h)

private theorem u3 {p : T → T → T → Z}
    (a : ∀ x, Stable x → ∀ y, Stable y → ∀ z, Stable z → Template (p x y z)) :
    Template (all₃ p) :=
  univ fun x h => u2 (a x h)

private theorem e2 {p : T → T → Z} (a : ∀ x, Stable x → ∀ y, Stable y → Template (p x y)) :
    Template (ex₂ p) :=
  exist fun x h => exist (a x h)

private theorem e3 {p : T → T → T → Z}
    (a : ∀ x, Stable x → ∀ y, Stable y → ∀ z, Stable z → Template (p x y z)) :
    Template (ex₃ p) :=
  exist fun x h => e2 (a x h)

private theorem onS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (onSet a p) :=
  univ fun x X => arr (mem X A) (h x X)

private theorem inS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (inSet a p) :=
  exist fun x X => conj (mem X A) (h x X)

private theorem subS {a b : T} (A : Stable a) (B : Stable b) : Template (subSet a b) :=
  onS A fun _ X => mem X B

private theorem empty {a : T} (A : Stable a) : Template (emptyZ a) :=
  univ fun _ X => neg (mem X A)

private theorem succ {a b : T} (A : Stable a) (B : Stable b) : Template (succZ a b) :=
  univ fun _ X => equiv (mem X B) (disj (mem X A) (eqn X A))

private theorem pr {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (pairZ p x y) :=
  univ fun _ Zt => equiv (mem Zt P) (disj (eqn Zt X) (eqn Zt Y))

private theorem op {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (ordered p x y) :=
  e2 fun _ U _ V => conj (pr U X X) (conj (pr V X Y) (pr P U V))

private theorem entry {f x y : T} (F : Stable f) (X : Stable x) (Y : Stable y) :
    Template (atZ f x y) :=
  inS F fun _ P => op P X Y

private theorem omegaSet {a : T} (A : Stable a) : Template (omegaZ a) :=
  univ fun _ X => equiv (mem X A) (natural X)

private theorem trans {a : T} (A : Stable a) : Template (transZ a) :=
  onS A fun _ X => subS X A

private theorem ord {a : T} (A : Stable a) : Template (ordinal a) :=
  conj (trans A) (conj (onS A fun _ X => trans X)
    (onS A fun _ X => onS A fun _ Y => disj (mem X Y) (disj (eqn X Y) (mem Y X))))


private theorem surjection {f a b : T} (F : Stable f) (A : Stable a) (B : Stable b) :
    Template (onto f a b) :=
  conj (map F A B) (onS B fun _ Y => inS A fun _ X => entry F X Y)

private theorem injection {f a : T} (F : Stable f) (A : Stable a) :
    Template (injOn f a) :=
  onS A fun _ X => onS A fun _ Y => univ fun _ Zt =>
    arr (conj (entry F X Zt) (entry F Y Zt)) (eqn X Y)

private theorem bijection {f a b : T} (F : Stable f) (A : Stable a) (B : Stable b) :
    Template (bijects f a b) :=
  conj (surjection F A B) (injection F A)

private theorem card {w a : T} (W : Stable w) (A : Stable a) :
    Template (cardinalAbove w a) :=
  conj (ord A) (conj (mem W A) (onS A fun _ B => neg (exist fun _ F => bijection F B A)))

private theorem traceType {x b k : T} (X : Stable x) (B : Stable b) (K : Stable k) :
    Template (orderType x b k) :=
  e2 fun _ Tt _ F =>
    conj (univ fun _ Zt => equiv (mem Zt Tt) (conj (mem Zt X) (mem Zt B)))
      (conj (bijection F K Tt)
        (onS K fun _ I => onS K fun _ J => u2 fun _ U _ V =>
          arr (conj (entry F I U) (entry F J V)) (equiv (mem I J) (mem U V))))

private theorem seq {n w k a t : T} (N' : Stable n) (W : Stable w) (K : Stable k)
    (A : Stable a) (Tt : Stable t) : Template (indices n w k a t) :=
  e2 fun _ D _ O => conj (succ N' D) (conj (empty O) (conj (func K D)
    (conj (entry K O A) (conj (entry K N' Tt)
      (conj (onS D fun _ I => exist fun _ X => conj (entry K I X) (card W X))
        (onS D fun _ I => onS D fun _ J => arr (mem I J)
          (e2 fun _ X _ Y => conj (entry K I X) (conj (entry K J Y) (mem X Y)))))))))

private theorem filter {i u : T} (I : Stable i) (U : Stable u) : Template (ultra i u) :=
  conj (mem I U)
    (conj (onS U fun _ X => conj (subS X I) (neg (empty X)))
      (conj (onS U fun _ X => univ fun _ Y => arr (conj (subS X Y) (subS Y I)) (mem Y U))
        (conj (onS U fun _ X => onS U fun _ Y => inS U fun _ D => univ fun _ R =>
            equiv (mem R D) (conj (mem R X) (mem R Y)))
          (univ fun _ X => arr (subS X I) (exist fun _ Y =>
            conj (univ fun _ R => equiv (mem R Y) (conj (mem R I) (neg (mem R X))))
              (equiv (mem X U) (neg (mem Y U))))))))

private theorem closed {i u k : T} (I : Stable i) (U : Stable u) (K : Stable k) :
    Template (completeAt i u k) :=
  onS K fun _ B => univ fun _ F => arr (map F B U)
    (inS U fun _ X => univ fun _ R => equiv (mem R X) (conj (mem R I)
      (onS B fun _ J => exist fun _ Y => conj (entry F J Y) (mem R Y))))

private theorem fineAt {i u t : T} (I : Stable i) (U : Stable u) (Tt : Stable t) :
    Template (fine i u t) :=
  onS Tt fun _ A => inS U fun _ X => univ fun _ R =>
    equiv (mem R X) (conj (mem R I) (mem A R))

private theorem normalAt {i u t : T} (I : Stable i) (U : Stable u) (Tt : Stable t) :
    Template (normal i u t) :=
  univ fun _ F => arr (map F Tt U) (inS U fun _ X => univ fun _ R =>
    equiv (mem R X) (conj (mem R I)
      (onS R fun _ A => exist fun _ Y => conj (entry F A Y) (mem R Y))))

private theorem support {i u k n : T} (I : Stable i) (U : Stable u) (K : Stable k)
    (N' : Stable n) : Template (concentrates i u k n) :=
  inS U fun _ X => univ fun _ R => equiv (mem R X) (conj (mem R I)
    (onS N' fun _ A => e3 fun _ J _ X' _ Y => conj (succ A J)
      (conj (entry K A X') (conj (entry K J Y) (traceType R Y X')))))

theorem measure {n : T} (N' : Stable n) : Template (huge n) :=
  conj (natural N') (conj (neg (empty N'))
    (e3 fun _ W _ K _ A => e3 fun _ Tt _ I _ U =>
      conj (omegaSet W) (conj (seq N' W K A Tt)
        (conj (univ fun _ X => equiv (mem X I) (subS X Tt))
          (conj (filter I U) (conj (closed I U A)
            (conj (fineAt I U Tt) (conj (normalAt I U Tt) (support I U K N')))))))))

theorem choice : Template Transfer.choiceZ :=
  univ fun _ A => arr (onS A fun _ X => neg (empty X)) (exist fun _ F =>
    conj (func F A) (onS A fun _ X => inS X fun _ Y => entry F X Y))

#print axioms measure
#print axioms choice
end LTF.HUGE.Literals

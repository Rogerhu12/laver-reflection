import LTF.HUGE.Theory
import LTF.EXPORT.SchemeCodes

/-! One construction of the measure and choice formulas. Each builder
may track arithmetic values, scope, or actual finite syntax. -/
namespace LTF.EXPORT.SchemeCode.Reify.Builder
open LaverReflection hiding eqn arr
open LTF.HUGE
universe u
variable (kit : Builder.{u})

def bi {p q : Z} (a : kit.out p) (b : kit.out q) :
    kit.out (joinZ LaverReflection.iffS p q) :=
  kit.conj (kit.arr a b) (kit.arr b a)

def bothAll {p : T → T → Z} (a : ∀ x, kit.name x → ∀ y, kit.name y → kit.out (p x y)) :
    kit.out (all₂ p) :=
  kit.univ fun x h => kit.univ (a x h)

def bothSome {p : T → T → Z} (a : ∀ x, kit.name x → ∀ y, kit.name y → kit.out (p x y)) :
    kit.out (ex₂ p) :=
  kit.exist fun x h => kit.exist (a x h)

def onDomain {a : T} {p : T → Z} (A : kit.name a) (h : ∀ x, kit.name x → kit.out (p x)) :
    kit.out (onSet a p) :=
  kit.univ fun x X => kit.arr (kit.mem X A) (h x X)

def inDomain {a : T} {p : T → Z} (A : kit.name a) (h : ∀ x, kit.name x → kit.out (p x)) :
    kit.out (inSet a p) :=
  kit.exist fun x X => kit.conj (kit.mem X A) (h x X)

def contained {a b : T} (A : kit.name a) (B : kit.name b) : kit.out (subSet a b) :=
  kit.onDomain A fun _ X => kit.mem X B

def voidSet {a : T} (A : kit.name a) : kit.out (emptyZ a) :=
  kit.univ fun _ X => kit.neg (kit.mem X A)

def surjection {f a b : T} (F : kit.name f) (A : kit.name a) (B : kit.name b) :
    kit.out (onto f a b) :=
  kit.conj (kit.map F A B) (kit.onDomain B fun _ Y => kit.inDomain A fun _ X => kit.entry F X Y)

def injection {f a : T} (F : kit.name f) (A : kit.name a) :
    kit.out (injOn f a) :=
  kit.onDomain A fun _ X => kit.onDomain A fun _ Y => kit.univ fun _ Zt =>
    kit.arr (kit.conj (kit.entry F X Zt) (kit.entry F Y Zt)) (kit.eqn X Y)

def bijection {f a b : T} (F : kit.name f) (A : kit.name a) (B : kit.name b) :
    kit.out (bijects f a b) :=
  kit.conj (kit.surjection F A B) (kit.injection F A)

def card {w a : T} (W : kit.name w) (A : kit.name a) :
    kit.out (cardinalAbove w a) :=
  kit.conj (kit.ord A) (kit.conj (kit.mem W A) (kit.onDomain A fun _ B => kit.neg (kit.exist fun _ F => kit.bijection F B A)))

def traceType {x b k : T} (X : kit.name x) (B : kit.name b) (K : kit.name k) :
    kit.out (orderType x b k) :=
  kit.bothSome fun _ Tt _ F =>
    kit.conj (kit.univ fun _ Zt => kit.bi (kit.mem Zt Tt) (kit.conj (kit.mem Zt X) (kit.mem Zt B)))
      (kit.conj (kit.bijection F K Tt)
        (kit.onDomain K fun _ I => kit.onDomain K fun _ J => kit.bothAll fun _ U _ V =>
          kit.arr (kit.conj (kit.entry F I U) (kit.entry F J V)) (kit.bi (kit.mem I J) (kit.mem U V))))

def orbits {n w k a t : T} (N' : kit.name n) (W : kit.name w) (K : kit.name k)
    (A : kit.name a) (Tt : kit.name t) : kit.out (indices n w k a t) :=
  kit.bothSome fun _ D _ O => kit.conj (kit.succ N' D) (kit.conj (kit.voidSet O) (kit.conj (kit.func K D)
    (kit.conj (kit.entry K O A) (kit.conj (kit.entry K N' Tt)
      (kit.conj (kit.onDomain D fun _ I => kit.exist fun _ X => kit.conj (kit.entry K I X) (kit.card W X))
        (kit.onDomain D fun _ I => kit.onDomain D fun _ J => kit.arr (kit.mem I J)
          (kit.bothSome fun _ X _ Y => kit.conj (kit.entry K I X) (kit.conj (kit.entry K J Y) (kit.mem X Y)))))))))

def ultrafilter {i u : T} (I : kit.name i) (U : kit.name u) : kit.out (ultra i u) :=
  kit.conj (kit.mem I U)
    (kit.conj (kit.onDomain U fun _ X => kit.conj (kit.contained X I) (kit.neg (kit.voidSet X)))
      (kit.conj (kit.onDomain U fun _ X => kit.univ fun _ Y => kit.arr (kit.conj (kit.contained X Y) (kit.contained Y I)) (kit.mem Y U))
        (kit.conj (kit.onDomain U fun _ X => kit.onDomain U fun _ Y => kit.inDomain U fun _ D => kit.univ fun _ R =>
            kit.bi (kit.mem R D) (kit.conj (kit.mem R X) (kit.mem R Y)))
          (kit.univ fun _ X => kit.arr (kit.contained X I) (kit.exist fun _ Y =>
            kit.conj (kit.univ fun _ R => kit.bi (kit.mem R Y) (kit.conj (kit.mem R I) (kit.neg (kit.mem R X))))
              (kit.bi (kit.mem X U) (kit.neg (kit.mem Y U))))))))

def intersections {i u k : T} (I : kit.name i) (U : kit.name u) (K : kit.name k) :
    kit.out (completeAt i u k) :=
  kit.onDomain K fun _ B => kit.univ fun _ F => kit.arr (kit.map F B U)
    (kit.inDomain U fun _ X => kit.univ fun _ R => kit.bi (kit.mem R X) (kit.conj (kit.mem R I)
      (kit.onDomain B fun _ J => kit.exist fun _ Y => kit.conj (kit.entry F J Y) (kit.mem R Y))))

def fineAt {i u t : T} (I : kit.name i) (U : kit.name u) (Tt : kit.name t) :
    kit.out (fine i u t) :=
  kit.onDomain Tt fun _ A => kit.inDomain U fun _ X => kit.univ fun _ R =>
    kit.bi (kit.mem R X) (kit.conj (kit.mem R I) (kit.mem A R))

def normalAt {i u t : T} (I : kit.name i) (U : kit.name u) (Tt : kit.name t) :
    kit.out (normal i u t) :=
  kit.univ fun _ F => kit.arr (kit.map F Tt U) (kit.inDomain U fun _ X => kit.univ fun _ R =>
    kit.bi (kit.mem R X) (kit.conj (kit.mem R I)
      (kit.onDomain R fun _ A => kit.exist fun _ Y => kit.conj (kit.entry F A Y) (kit.mem R Y))))

def support {i u k n : T} (I : kit.name i) (U : kit.name u) (K : kit.name k)
    (N' : kit.name n) : kit.out (concentrates i u k n) :=
  kit.inDomain U fun _ X => kit.univ fun _ R => kit.bi (kit.mem R X) (kit.conj (kit.mem R I)
    (kit.onDomain N' fun _ A => kit.e3 fun _ J _ X' _ Y => kit.conj (kit.succ A J)
      (kit.conj (kit.entry K A X') (kit.conj (kit.entry K J Y) (kit.traceType R Y X')))))

def hugeScheme {n : T} (N' : kit.name n) : kit.out (huge n) :=
  kit.conj (kit.natural N') (kit.conj (kit.neg (kit.voidSet N'))
    (kit.e3 fun _ W _ K _ A => kit.e3 fun _ Tt _ I _ U =>
      kit.conj (kit.omegaSet W) (kit.conj (kit.orbits N' W K A Tt)
        (kit.conj (kit.univ fun _ X => kit.bi (kit.mem X I) (kit.contained X Tt))
          (kit.conj (kit.ultrafilter I U) (kit.conj (kit.intersections I U A)
            (kit.conj (kit.fineAt I U Tt) (kit.conj (kit.normalAt I U Tt) (kit.support I U K N')))))))))

def axiomChoice : kit.out Transfer.choiceZ :=
  kit.univ fun _ A => kit.arr (kit.onDomain A fun _ X => kit.neg (kit.voidSet X)) (kit.exist fun _ F =>
    kit.conj (kit.func F A) (kit.onDomain A fun _ X => kit.inDomain X fun _ Y => kit.entry F X Y))

end LTF.EXPORT.SchemeCode.Reify.Builder

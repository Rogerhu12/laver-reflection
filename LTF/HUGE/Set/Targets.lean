import LTF.HUGE.Pointwise
import LTF.TOP2.TableCoding
import LTF.G.Ranks
import LTF.CHOICE.Scope

/-! Semantic interfaces for the *same* internal index as the scheme.
An arbitrary set here is an element of a membership structure. -/
namespace LTF.HUGE.Standard
open G
open B.ArithGraph (InOmega)
variable {X : Type} (r : X → X → Prop)

def GraphOn (f d : X) :=
  (∀ p, r p f → ∃ x y, r x d ∧ OP r x y p) ∧ FunctionalOn r (Reads r f) d

def Bijection (f a b : X) :=
  (MapsTo r f a b ∧ ∀ y, r y b → ∃ x, r x a ∧ Reads r f x y) ∧
  ∀ x, r x a → ∀ y, r y a → ∀ z, Reads r f x z ∧ Reads r f y z → x = y

def CardinalAbove (w a : X) :=
  Ordinal r a ∧ r w a ∧ ∀ b, r b a → ¬ ∃ f, Bijection r f b a

def TraceType (x b k : X) :=
  ∃ t f, (∀ z, r z t ↔ r z x ∧ r z b) ∧ Bijection r f k t ∧
    ∀ i, r i k → ∀ j, r j k → ∀ u v, Reads r f i u ∧ Reads r f j v → (r i j ↔ r u v)

def Indices (n w K k t : X) :=
  ∃ D o, Next r n D ∧ EmptyAt r o ∧ GraphOn r K D ∧ Reads r K o k ∧ Reads r K n t ∧
    (∀ i, r i D → ∃ a, Reads r K i a ∧ CardinalAbove r w a) ∧
    ∀ i, r i D → ∀ j, r j D → r i j → ∃ a b, Reads r K i a ∧ Reads r K j b ∧ r a b

def Ultra (I U : X) :=
  r I U ∧ (∀ a, r a U → G.Sub r a I ∧ ¬ EmptyAt r a) ∧
  (∀ a, r a U → ∀ b, G.Sub r a b ∧ G.Sub r b I → r b U) ∧
  (∀ a, r a U → ∀ b, r b U → ∃ c, r c U ∧ ∀ x, r x c ↔ r x a ∧ r x b) ∧
  ∀ a, G.Sub r a I → ∃ b, (∀ x, r x b ↔ r x I ∧ ¬ r x a) ∧ (r a U ↔ ¬ r b U)

def CompleteAt (I U k : X) :=
  ∀ b, r b k → ∀ f, MapsTo r f b U →
    ∃ a, r a U ∧ ∀ x, r x a ↔ r x I ∧ (∀ i, r i b → ∃ y, Reads r f i y ∧ r x y)

def Fine (I U t : X) :=
  ∀ i, r i t → ∃ a, r a U ∧ ∀ x, r x a ↔ r x I ∧ r i x

def Normal (I U t : X) :=
  ∀ f, MapsTo r f t U →
    ∃ a, r a U ∧ ∀ x, r x a ↔ r x I ∧ (∀ i, r i x → ∃ y, Reads r f i y ∧ r x y)

def Concentrates (I U K n : X) :=
  ∃ a, r a U ∧ ∀ x, r x a ↔ r x I ∧
    (∀ i, r i n → ∃ j p q, Next r i j ∧ Reads r K i p ∧ Reads r K j q ∧ TraceType r x q p)

def HasMeasure (n : X) :=
  InOmega r n ∧ ¬ EmptyAt r n ∧ ∃ w K k t I U,
    (∀ i, r i w ↔ InOmega r i) ∧ Indices r n w K k t ∧
    (∀ x, r x I ↔ G.Sub r x t) ∧ Ultra r I U ∧ CompleteAt r I U k ∧ Fine r I U t ∧
    Normal r I U t ∧ Concentrates r I U K n

def Critical (e l n : X) :=
  ∃ D K, Next r n D ∧ MapsTo r K D l ∧
    (∃ o k, EmptyAt r o ∧ Reads r K o k ∧ Ordinal r k ∧ ¬ Reads r e k k ∧
      ∀ a, r a k → Reads r e a a) ∧
    ∀ i, r i n → ∃ j x y, Next r i j ∧ Reads r K i x ∧ Reads r K j y ∧ Reads r e x y

def HasEmbedding (n : X) :=
  InOmega r n ∧ ∃ w l m, (∀ i, r i w ↔ InOmega r i) ∧
    Limit r l ∧ Limit r m ∧ r w l ∧ r l m ∧ ∃ V W e,
    RankStage r l V ∧ RankStage r m W ∧
    Internal.Elementary r (TOP2.internalForms r) w e V W ∧ Critical r e l n

end LTF.HUGE.Standard

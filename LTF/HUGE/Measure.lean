import LTF.Transfer.Interface

/-!
The finite huge-cardinal scheme in the language of pure membership.
The carrier of the ultrafilter is the full powerset of the last
cardinal. Neither the sequence nor its first member is shared across
different axiom instances. See Definition 23.1 of the long manuscript.
-/
namespace LTF.HUGE
open LaverReflection

local infix:50 " ≡ₛ " => eqZ
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:35 " ∨ₛ " => joinZ orS
local infixr:30 " →ₛ " => joinZ impS
local infix:25 " ↔ₛ " => joinZ iffS

def onto (f A B : T) : Z :=
  maps f A B ∧ₛ (onSet B fun y => inSet A fun x => atZ f x y)

def injOn (f A : T) : Z :=
  onSet A fun x => onSet A fun y => allZ fun z =>
    atZ f x z ∧ₛ atZ f y z →ₛ x ≡ₛ y

def bijects (f A B : T) : Z := onto f A B ∧ₛ injOn f A

def cardinalAbove (w a : T) : Z :=
  ordinal a ∧ₛ w ∈ₛ a ∧ₛ
    (onSet a fun b => notZ (exZ fun f => bijects f b a))

/-- The map is an order isomorphism from k to the indicated trace of x. -/
def orderType (x b k : T) : Z :=
  ex₂ fun t f =>
    (allZ fun z => z ∈ₛ t ↔ₛ z ∈ₛ x ∧ₛ z ∈ₛ b) ∧ₛ
    bijects f k t ∧ₛ
    (onSet k fun i => onSet k fun j => all₂ fun u v =>
      atZ f i u ∧ₛ atZ f j v →ₛ (i ∈ₛ j ↔ₛ u ∈ₛ v))

def indices (n w K k t : T) : Z :=
  ex₂ fun D o => succZ n D ∧ₛ emptyZ o ∧ₛ
    functionOn K D ∧ₛ atZ K o k ∧ₛ atZ K n t ∧ₛ
    (onSet D fun i => exZ fun a => atZ K i a ∧ₛ cardinalAbove w a) ∧ₛ
    (onSet D fun i => onSet D fun j => i ∈ₛ j →ₛ
      (ex₂ fun a b => atZ K i a ∧ₛ atZ K j b ∧ₛ a ∈ₛ b))

def ultra (I U : T) : Z :=
  I ∈ₛ U ∧ₛ
  (onSet U fun X => subSet X I ∧ₛ notZ (emptyZ X)) ∧ₛ
  (onSet U fun X => allZ fun Y => subSet X Y ∧ₛ subSet Y I →ₛ Y ∈ₛ U) ∧ₛ
  (onSet U fun X => onSet U fun Y => inSet U fun Z' =>
    allZ fun x => x ∈ₛ Z' ↔ₛ x ∈ₛ X ∧ₛ x ∈ₛ Y) ∧ₛ
  (allZ fun X => subSet X I →ₛ (exZ fun Y =>
    (allZ fun x => x ∈ₛ Y ↔ₛ x ∈ₛ I ∧ₛ notZ (x ∈ₛ X)) ∧ₛ
    (X ∈ₛ U ↔ₛ notZ (Y ∈ₛ U))))

/-- Intersections are relative to I, including the empty intersection. -/
def completeAt (I U k : T) : Z :=
  onSet k fun b => allZ fun f => maps f b U →ₛ
    (inSet U fun X => allZ fun x =>
      x ∈ₛ X ↔ₛ x ∈ₛ I ∧ₛ (onSet b fun i => exZ fun Y => atZ f i Y ∧ₛ x ∈ₛ Y))

def fine (I U t : T) : Z :=
  onSet t fun a => inSet U fun X => allZ fun x =>
    x ∈ₛ X ↔ₛ x ∈ₛ I ∧ₛ a ∈ₛ x

def normal (I U t : T) : Z :=
  allZ fun f => maps f t U →ₛ
    (inSet U fun X => allZ fun x =>
      x ∈ₛ X ↔ₛ x ∈ₛ I ∧ₛ (onSet x fun a => exZ fun Y => atZ f a Y ∧ₛ x ∈ₛ Y))

def concentrates (I U K n : T) : Z :=
  inSet U fun X => allZ fun x =>
    x ∈ₛ X ↔ₛ x ∈ₛ I ∧ₛ (onSet n fun i => ex₃ fun j a b =>
      succZ i j ∧ₛ atZ K i a ∧ₛ atZ K j b ∧ₛ orderType x b a)

def huge (n : T) : Z :=
  natZ n ∧ₛ notZ (emptyZ n) ∧ₛ
    (ex₃ fun w K k => ex₃ fun t I U =>
      omegaZ w ∧ₛ indices n w K k t ∧ₛ
      (allZ fun x => x ∈ₛ I ↔ₛ subSet x t) ∧ₛ
      ultra I U ∧ₛ completeAt I U k ∧ₛ fine I U t ∧ₛ
      normal I U t ∧ₛ concentrates I U K n)

end LTF.HUGE

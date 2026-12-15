import LTF.TOPJOIN.Logic
import LTF.DESCENT.TrialLabels

/-! Charges at index i. Four steps install a geometric witness,
six steps are reserved for arithmetic, and one step decides
the internal formula at i, with a counterexample if needed. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}

abbrev Site (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Pinned L (Env.slots p d)

noncomputable abbrev fieldFrame (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Pinned.frame L (Env.slots p d)

variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}

def code (w : Site L p d) := addr w.point.time w.src w.point.arg

def Keeps (B : Test (fieldFrame L p d)) (x : M) :=
  ∀ {w z : Site L p d}, Pinned.alter (Env.edit p d) x w z → B w → B z

def Recorded (B : Test (fieldFrame L p d)) :=
  ∃ R : M → Prop, Definable R ∧ ∀ w, R (code w) ↔ B w

def Indexed (J : M → Test (fieldFrame L p d)) (k : M) :=
  ∃ R : M → M → Prop, Definable₂ R ∧ ∀ i, lt i k → ∀ w, R i (code w) ↔ J i w

def CoreSlot (i x : M) :=
  (x = i ∧ (∃ y, i = pair (num 1) y ∨ i = pair (num 5) y)) ∨
  x = pair (num 7) i ∨ x = pair (num 8) i ∨ x = pair (num 9) i

def AuxSlot (i x : M) := x = pair (num 11) i ∨ x = pair (num 12) i ∨
  x = pair (num 18) i ∨ x = pair (num 19) i

def AuxStart (x : M) := x = pair (num 13) (num 0) ∨ x = pair (num 14) (num 0) ∨
  x = pair (num 15) (num 0) ∨ x = pair (num 16) (num 0) ∨ x = pair (num 17) (num 0)

def AnySlot (i x : M) := CoreSlot i x ∨ AuxSlot i x ∨ x = fresh i

structure Extra (L : Series T h H l) (p : Env.Finite P b) (d k v : M)
    (hd : lt d H) where
  init : Test (fieldFrame L p d)
  post : M → Test (fieldFrame L p d)
  initDef : Recorded init
  postDef : Indexed post k
  initKeep : ∀ {i x}, lt i k → AnySlot i x → Keeps init x
  postKeep : ∀ {i a x}, lt i a → lt a k → AnySlot a x → Keeps (post i) x
  postFresh : ∀ {i}, lt i k → Keeps (post i) (fresh i)
  beginAt : ∀ {n} {B : Test (fieldFrame L p d)} {w z : Site L p d},
    (∀ x, AuxStart x → Keeps B x) → Pinned.Step n w z → lt (num 3) w.point.time → B w →
    ∃ y u, Pinned.Step n y u ∧ B y ∧ init y
  advance : ∀ {i n} {B : Test (fieldFrame L p d)} {w z : Site L p d}, lt i k →
    (∀ x, AuxSlot i x → Keeps B x) → Pinned.Step (add (num 6) n) w z →
    B w → init w → (∀ a, lt a i → post a w) →
    kept (tests L (Env.slots p d) v hd) i w.point →
    ∃ y u, Pinned.Step n y u ∧ B y ∧ post i y

structure Core (L : Series T h H l) (p : Env.Finite P b) (d k v : M)
    (hd : lt d H) where
  init : Test (fieldFrame L p d)
  post : M → Test (fieldFrame L p d)
  initDef : Recorded init
  postDef : Indexed post k
  initKeep : ∀ {i x}, lt i k → AnySlot i x → Keeps init x
  startKeep : ∀ {x}, AuxStart x → Keeps init x
  postKeep : ∀ {i a x}, lt i a → lt a k → AnySlot a x → Keeps (post i) x
  postAux : ∀ {i x}, lt i k → AuxSlot i x → Keeps (post i) x
  postFresh : ∀ {i}, lt i k → Keeps (post i) (fresh i)
  advance : ∀ {i n} {B : Test (fieldFrame L p d)} {w z : Site L p d}, lt i k →
    (∀ x, CoreSlot i x → Keeps B x) → Pinned.Step (add (num 4) n) w z →
    B w → init w → (∀ a, lt a i → post a w) →
    kept (tests L (Env.slots p d) v hd) i w.point →
    ∃ y u, Pinned.Step n y u ∧ B y ∧ post i y

end LTF.TOPJOIN

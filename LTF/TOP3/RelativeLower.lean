import LTF.TOP3.RelativeMember

/-! When both labels are already present, raising the domain adds
no new membership between them. Hence persistent nonmembership can
be tested using the first coordinate alone. This keeps the comparison
at exactly the original atomic height. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n j x y z u v : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop}

def Down (P : Slots T h M) (raw : M → M → M → Prop) :=
  ∀ {u v x y}, P.ok u x → P.ok u y → le u v → lt v s → raw v x y → raw u x y

def lowBad (P : Slots T h M) (raw : M → M → M → Prop) (u x y : M) :=
  ∀ j, Row T h j → lt (T.action j u) s →
    ¬ raw (T.action j u) (P.push j x) (P.push j y)

def lowMiss (P : Slots T h M) (raw : M → M → M → Prop) (u x y : M) :=
  ∃ z, P.ok u z ∧ raw u z x ∧ lowBad P raw u z y

theorem lowBad.move (a : P.ok u x) (b : P.ok u y) (w : Row T h j)
    (p : lowBad P raw u x y) :
    lowBad P raw (T.action j u) (P.push j x) (P.push j y) := by
  intro k r l hit
  obtain ⟨q,c⟩ := compose T k j
  have m : lt (T.action q u) s := by rw [c.action]; exact l
  apply p q (c.row r w) m
  rw [← P.mul a r w c m,← P.mul b r w c m,c.action]
  exact hit

theorem lowBad.raise (down : Down P raw) (a : P.ok u x) (b : P.ok u y)
    (k : le u v) (p : lowBad P raw u x y) : lowBad P raw v x y := by
  intro j w m hit
  have t : le (T.action j u) (T.action j v) := T.act_mono k
  have sm := lt_of_le_of_lt t m
  exact p j w sm (down (P.valid a w sm) (P.valid b w sm) t m hit)

theorem lowBad.clash (f : le h s) (l : lt u s) (a : P.ok u x) (b : P.ok u y)
    (p : lowBad P raw u x y) (t : raw u x y) : False := by
  have e := T.atZero (le_of_lt l)
  apply p _ (Row.zero T f) (by rw [e]; exact l)
  rw [P.unit a,P.unit b,e]
  exact t

variable (R : Rows P raw) (down : Down P raw)
include R in
theorem lowMiss.move (a : P.ok u x) (b : P.ok u y) (w : Row T h j) (m : lt (T.action j u) s)
    (p : lowMiss P raw u x y) :
    lowMiss P raw (T.action j u) (P.push j x) (P.push j y) := by
  obtain ⟨z,o,t,f⟩ := p
  exact ⟨_,P.valid o w m,R.move a w m t,lowBad.move o b w f⟩

include R down in
theorem lowMiss.raise (a : P.ok u x) (b : P.ok u y) (k : le u v) (l : lt v s)
    (p : lowMiss P raw u x y) : lowMiss P raw v x y := by
  obtain ⟨z,o,t,f⟩ := p
  exact ⟨z,P.extend o k l,R.up a k l t,lowBad.raise down o b k f⟩

def lowDiff (R : Rows P raw) (down : Down P raw) : Relation P (num 0) where
  holds d C := lowMiss P raw (C (num 0)) d.1 d.2 ∨ lowMiss P raw (C (num 0)) d.2 d.1
  move _ o w m a :=
    a.imp (lowMiss.move R o.1 o.2 w m) (lowMiss.move R o.2 o.1 w m)
  raise _ g o _ k a :=
    a.imp (lowMiss.raise R down o.1 o.2 k g.top) (lowMiss.raise R down o.2 o.1 k g.top)

abbrev lowEq (R : Rows P raw) (down : Down P raw) : Relation P (S (num 0)) :=
  (lowDiff R down).deny

abbrev lowMem (R : Rows P raw) (down : Down P raw) : Relation P (S (num 0)) :=
  through R (lowEq R down)

theorem lowSymm (p : (lowEq R down).holds (x,y) C) :
    (lowEq R down).holds (y,x) C :=
  fun j w k g => p j w k (Or.elim g Or.inr Or.inl)

theorem lowRefl (f : Front s h (S (num 0)) C) (o : P.ok (C (num 0)) x) :
    (lowEq R down).holds (x,x) C := by
  intro j w k no
  have t := (f.map k).bound (zero_le _)
  have a := P.valid o w t
  have bad : ¬ lowMiss P raw (image T j C (num 0)) (P.push j x) (P.push j x) := by
    rintro ⟨z,l,q,b⟩
    exact lowBad.clash f.base t l a b q
  exact Or.elim no bad bad

theorem noLowMiss (f : Front s h (S (num 0)) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (e : (lowEq R down).holds (x,y) C) :
    ¬ lowMiss P raw (C (num 0)) x y :=
  fun q => (lowDiff R down).clash (x := (x,y)) f ⟨a,b⟩ (.inl q) e

#print axioms lowRefl
#print axioms noLowMiss
end LTF.TOP3.Command.Relative

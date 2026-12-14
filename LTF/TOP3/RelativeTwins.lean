import LTF.TOP3.RelativeLower
import LTF.TOP3.RelativeVacant

/-! The two singleton presentations obtained from different empty
labels need special care. Movement preserves both empty labels and
their singleton membership tests. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows layer members)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z a b r u v : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
  {L : Series T h H l} {C : M → M}

def Lone (P : Slots T h M) (raw : M → M → M → Prop) (u x a : M) :=
  ∀ j, Row T h j → lt (T.action j u) s → ∀ v z, raw v z (P.push j a) ↔ P.push j x = z

structure Twins (P : Slots T h M) (raw : M → M → M → Prop) (u x y a b : M) : Prop where
  ax : P.ok u x
  by' : P.ok u y
  aa : P.ok u a
  bb : P.ok u b
  vx : Vacant P raw u x
  vy : Vacant P raw u y
  apart : ∀ j, Row T h j → lt (T.action j u) s → P.push j x ≠ P.push j y
  left : Lone P raw u x a
  right : Lone P raw u y b

theorem Vacant.move (o : P.ok u x) (f : Vacant P raw u x) (w : Row T h j)
    (m : lt (T.action j u) s) : Vacant P raw (T.action j u) (P.push j x) := by
  intro k p l v y
  obtain ⟨q,c⟩ := compose T k j
  have d : lt (T.action q u) s := by rw [c.action]; exact l
  rw [P.mul o p w c d]
  exact f q (c.row p w) d v y

theorem Lone.move (o : P.ok u x) (t : P.ok u a) (f : Lone P raw u x a)
    (w : Row T h j) (m : lt (T.action j u) s) :
    Lone P raw (T.action j u) (P.push j x) (P.push j a) := by
  intro k p l v y
  obtain ⟨q,c⟩ := compose T k j
  have d : lt (T.action q u) s := by rw [c.action]; exact l
  rw [P.mul o p w c d,P.mul t p w c d]
  exact f q (c.row p w) d v y

theorem Twins.move (f : Twins P raw u x y a b) (w : Row T h j)
    (m : lt (T.action j u) s) :
    Twins P raw (T.action j u) (P.push j x) (P.push j y) (P.push j a) (P.push j b) := by
  refine ⟨P.valid f.ax w m,P.valid f.by' w m,P.valid f.aa w m,P.valid f.bb w m,
    Vacant.move f.ax f.vx w m,Vacant.move f.by' f.vy w m,?_,
    Lone.move f.ax f.aa f.left w m,Lone.move f.by' f.bb f.right w m⟩
  intro k p l
  obtain ⟨q,c⟩ := compose T k j
  have d : lt (T.action q u) s := by rw [c.action]; exact l
  rw [P.mul f.ax p w c d,P.mul f.by' p w c d]
  exact f.apart q (c.row p w) d

theorem Twins.up (f : Twins P raw u x y a b) (d : le u v) (l : lt v s) :
    Twins P raw v x y a b := by
  have p {k : M} (m : lt (T.action k v) s) : lt (T.action k u) s :=
    lt_of_le_of_lt (T.act_mono d) m
  exact ⟨P.extend f.ax d l,P.extend f.by' d l,P.extend f.aa d l,P.extend f.bb d l,
    fun k w m => f.vx k w (p m),fun k w m => f.vy k w (p m),
    fun k w m => f.apart k w (p m),fun k w m => f.left k w (p m),
    fun k w m => f.right k w (p m)⟩

theorem Lone.read (f : Lone P raw u x a) (h₀ : le h s) (l : lt u s)
    (o : P.ok u x) (t : P.ok u a) (z : M) : raw u z a ↔ x = z := by
  have g := f _ (Row.zero T h₀) (by rw [T.atZero (le_of_lt l)]; exact l) u z
  rwa [P.unit t,P.unit o] at g

theorem Twins.miss (f : Twins P raw u x y a b) (h₀ : le h s) (l : lt u s) :
    lowMiss P raw u a b := by
  refine ⟨x,f.ax,(f.left.read h₀ l f.ax f.aa x).mpr rfl,?_⟩
  intro j w m t
  exact f.apart j w m ((f.right j w m _ _).mp t).symm

#print axioms Twins.miss
end LTF.TOP3.Command.Relative

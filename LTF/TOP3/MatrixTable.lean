import LTF.TOP3.MatrixGate
import LTF.TOP3.RelativeRows
import LTF.TOP3.RankUnique

/-! The table stores both signs of each internal code at the
appropriate age. Reading a child of smaller rank discards the
newest guards first. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)

def plus (B v c x z : M) := cell B v c (pair (num 0) (pair x z))

def minus (B v c x z : M) := cell B v c (pair (num 1) (pair x z))

def joinYes (B v a b i x z : M) :=
  Earlier (Rank.no a) i (minus B v a) x z ∨ Earlier (Rank.yes b) i (plus B v b) x z

def joinNo (B v a b i x z : M) :=
  Earlier (Rank.yes a) i (plus B v a) x z ∧ Earlier (Rank.no b) i (minus B v b) x z

def bindNo (L : Series T h H l) (e : Edit P) (R B v k a : M) :=
  counter L e R (Rank.no a) k (minus B v a)

def bindYes (L : Series T h H l) (e : Edit P) (K R B v k a : M) :=
  deny L P K R (Rank.no a) (bindNo L e R B v k a)

def caseOf (c : M) (f : M → Prop) (p q : M → M → Prop) (u : Prop) :=
  (∃ a, c = opposite a ∧ f a) ∨ (∃ a b, c = arrow a b ∧ p a b) ∨
    (∃ k a, c = quant k a ∧ q k a) ∨ (¬ Height.Nonleaf c ∧ u)

def readYes (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B v c x z : M) :=
  caseOf c (fun a => minus B v a x z)
    (fun a b => joinYes B v a b (Rank.yes c) x z)
    (fun k a => bindYes L e K R B v k a x z) (atom c x z)

def readNo (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B v c x z : M) :=
  caseOf c (fun a => plus B v a x z)
    (fun a b => joinNo B v a b (Rank.no c) x z)
    (fun k a => bindNo L e R B v k a x z) (deny L P K R (num 0) (atom c) x z)

def Shows (L : Series T h H l) (P : Slots T h M) (K R i : M)
    (U V : M → M → Prop) :=
  Keeps L P K R i U ∧ ∀ x z, Live K i x → Admits L P (add R i) z → (U x z ↔ V x z)

def Lines (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B v d : M) :=
  ∀ c, lt c d →
    Shows L P K R (Rank.yes c) (plus B v c) (readYes L e atom K R B v c) ∧
    Shows L P K R (Rank.no c) (minus B v c) (readNo L e atom K R B v c)

def Leaves (L : Series T h H l) (P : Slots T h M) (atom : M → M → M → Prop) (K R d : M) :=
  ∀ c, lt c d → ¬ Height.Nonleaf c → Keeps L P K R (num 0) (atom c)

def Wide (R H c : M) :=
  le (add R (Rank.yes c)) H ∧ le (add R (Rank.no c)) H

end LTF.TOP3.Command.Age.Matrix

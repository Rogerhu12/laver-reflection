import LTF.TOP3.MatrixCopy
import LTF.TOP3.MatrixLines

/-! Adding one two-sign row in the same PA model. Both signs
are assigned by a single application of bounded comprehension. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


def encode (U V : M → M → Prop) (a : M) :=
  ∃ x z, (a = pair (num 0) (pair x z) ∧ U x z) ∨
    (a = pair (num 1) (pair x z) ∧ V x z)

theorem atPlus : encode U V (pair (num 0) (pair x z)) ↔ U x z := by
  refine ⟨?_,fun h => ⟨x,z,.inl ⟨rfl,h⟩⟩⟩
  rintro ⟨y,t,⟨e,h⟩|⟨e,h⟩⟩
  · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj e).2
    exact h
  exact ((show (0 : Nat) ≠ 1 by decide) (num_inj.mp (pair_inj e).1)).elim

theorem atMinus : encode U V (pair (num 1) (pair x z)) ↔ V x z := by
  refine ⟨?_,fun h => ⟨x,z,.inr ⟨rfl,h⟩⟩⟩
  rintro ⟨y,t,⟨e,h⟩|⟨e,h⟩⟩
  · exact ((show (1 : Nat) ≠ 0 by decide) (num_inj.mp (pair_inj e).1)).elim
  obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj e).2
  exact h

def next (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B v d : M) :=
  encode (readYes L e atom K R B v d) (readNo L e atom K R B v d)

theorem nextDef (D : Access L e atom) (K R B v d : M) :
    Definable (next L e atom K R B v d) := by
  unfold Definable next encode
  repeat' first
    | apply app₄ (D.yesDef K R B)
    | apply app₄ (D.noDef K R B)
    | apply dp_ex
    | apply dp_or
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

def Fits (L : Series T h H l) (P : Slots T h M) (K R B i : M) :=
  ∀ x z, Live K i x → Admits L P (add R i) z →
    lt (pair (num 0) (pair x z)) B ∧ lt (pair (num 1) (pair x z)) B

theorem append (D : Access L e atom) (g : Lines L e atom K R B v d)
    (p : Wide R H d) (a : ¬ Height.Nonleaf d → Keeps L P K R (num 0) (atom d))
    (u : Fits L P K R B (Rank.yes d)) (t : Fits L P K R B (Rank.no d)) :
    ∃ w, Lines L e atom K R B w (S d) := by
  obtain ⟨w,f,h⟩ := Relative.Assembly.insert B v d (nextDef D K R B v d)
  have copy : Copy B w v d := f
  have k := closedNext g p a
  have z := copy.read (L := L) (e := e) (atom := atom) (K := K) (R := R) (le_refl _)
  have y : ∀ x z, Live K (Rank.yes d) x → Admits L P (add R (Rank.yes d)) z →
      (plus B w d x z ↔ readYes L e atom K R B v d x z) :=
    fun x z l r => (h _ (u x z l r).1).trans atPlus
  have n : ∀ x z, Live K (Rank.no d) x → Admits L P (add R (Rank.no d)) z →
      (minus B w d x z ↔ readNo L e atom K R B v d x z) :=
    fun x z l r => (h _ (t x z l r).2).trans atMinus
  refine ⟨w,?_⟩
  intro c l
  rcases lt_succ.mp l with l|rfl
  · exact copy.lines g c l
  rw [z.1,z.2]
  exact ⟨⟨k.1.sync y,y⟩,k.2.sync n,n⟩

#print axioms append
end LTF.TOP3.Command.Age.Matrix

import LTF.TOP3.MatrixProduce
import LTF.TOP3.SyntaxBinder

/-! Compare two cells at the same age, time and row, but possibly
with different assignments. Every quantified challenge is tested
at precisely the same gate on the two sides. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

def Twin (L : Series T h H l) (P : Slots T h M) (K R i : M)
    (F U V : M → M → Prop) :=
  ∀ x, Live K i x → Matches L P (add R i) F (U x) (V x)

namespace Twin

theorem replace (r : Twin L P K R i F U V)
    (left : ∀ x z, Live K i x → Admits L P (add R i) z → (U' x z ↔ U x z))
    (right : ∀ x z, Live K i x → Admits L P (add R i) z → (V' x z ↔ V x z)) :
    Twin L P K R i F U' V' := by
  intro x h
  exact (r x h).same (fun g => left x _ h ⟨_,_,_,rfl,g⟩)
    (fun g => right x _ h ⟨_,_,_,rfl,g⟩)

theorem earlierAt (r : Twin L P K R i F U V) (l : le i j) (g : le (add R j) H) :
    Twin L P K R j F (Earlier i j U) (Earlier i j V) := by
  intro x h
  obtain ⟨y,w⟩ := Stack.link l h
  exact ((r y (w.live h)).weaken g (add_le_add_left l R)).same
    (fun _ => earlier h w) (fun _ => earlier h w)

theorem disjoin (r : Twin L P K R i F U V) (q : Twin L P K R i F U' V') :
    Twin L P K R i F (fun x z => U x z ∨ U' x z) (fun x z => V x z ∨ V' x z) := by
  intro x h a j w z f g s
  exact or_congr (r x h a j w z f g s) (q x h a j w z f g s)

theorem conjoin (r : Twin L P K R i F U V) (q : Twin L P K R i F U' V') :
    Twin L P K R i F (fun x z => U x z ∧ U' x z) (fun x z => V x z ∧ V' x z) :=
  fun x h => (r x h).both (q x h)

theorem denyAt (r : Twin L P K R i F U V) (f : Portable P F) (g : le (add R (S i)) H) :
    Twin L P K R (S i) F (deny L P K R i U) (deny L P K R i V) := by
  intro x _ a j w z p q t
  rw [add_succ] at p q g
  have same (y : M) (k : Gate K i x y) :
      Denied L P (S (add R i)) (U y) (addr a j w) ↔
      Denied L P (S (add R i)) (V y) (addr a j z) := by
    obtain ⟨_,_,_,live,_⟩ := k
    exact (((r y live).weaken g (le_of_lt (lt_succ_self _))).denied g f) a j w z p q t
  exact ⟨fun m y k => (same y k).mp (m y k),fun m y k => (same y k).mpr (m y k)⟩

end Twin

def Corresponds (L : Series T h H l) (P : Slots T h M) (K R B v : M)
    (F : M → M → Prop) (a b : M) :=
  (Rank.yes a = Rank.yes b ∧ Rank.no a = Rank.no b) ∧
  Twin L P K R (Rank.yes a) F (plus B v a) (plus B v b) ∧
  Twin L P K R (Rank.no a) F (minus B v a) (minus B v b)

theorem pairedRead (g : Lines L e atom K R B v d)
    (f : lt a d) (k : lt b d) (q : Rank.yes a = Rank.yes b ∧ Rank.no a = Rank.no b)
    (pos : Twin L P K R (Rank.yes a) F
      (readYes L e atom K R B v a) (readYes L e atom K R B v b))
    (neg : Twin L P K R (Rank.no a) F
      (readNo L e atom K R B v a) (readNo L e atom K R B v b)) :
    Corresponds L P K R B v F a b := by
  have left := g a f
  have right := g b k
  rw [← q.1,← q.2] at right
  exact ⟨q,pos.replace left.1.2 right.1.2,neg.replace left.2.2 right.2.2⟩

#print axioms Twin.denyAt
#print axioms pairedRead
end LTF.TOP3.Command.Age.Matrix

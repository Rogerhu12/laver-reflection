import LTF.CHOICE.Scope
import LTF.CHOICE.LiftLadder

/-! The induction statement is a ground predicate. It only mentions
the stored orders and restrictions. It does not quantify over generic
filters, nor does induction require external well-foundedness. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

def Demand (q t p : X) :=
  Reads r L.graph t q ∧ ∃ u y v, Reads r F.bottom t u ∧ Reads r P.graph u p ∧
    Reads r D.image p y ∧ Reads r F.bottom y v ∧ Reads r P.graph u v

theorem demandFormula (q : X) : Formula r (F.Demand q) := by
  intro Δ instScope t p ht hp
  unfold Demand
  apply TypedPure.both (TypedPure.reads (.param L.graph) ht (.param q))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param F.bottom) (.wk (.wk (.wk ht))) (.wk (.wk .top)))
    (.both (TypedPure.reads (.param P.graph) (.wk (.wk .top)) (.wk (.wk (.wk hp))))
      (.both (TypedPure.reads (.param D.image) (.wk (.wk (.wk hp))) (.wk .top))
        (.both (TypedPure.reads (.param F.bottom) (.wk .top) .top)
          (TypedPure.reads (.param P.graph) (.wk (.wk .top)) .top))))

theorem demand (p : P.Cond) :
    F.Demand q.val t.val p.val ↔ Requires σ j q t p := by
  constructor
  · rintro ⟨h,u,y,v,a,b,c,d,e⟩
    rw [← (F.image p y).mp c] at d
    rw [← (F.store t u).mp a] at b e
    rw [← (F.store (j p) v).mp d] at e
    exact ⟨h,b,e⟩
  exact fun h => ⟨h.1,_,_,_,(F.store t _).mpr rfl,h.2.1,
    (F.image p _).mpr rfl,(F.store (j p) _).mpr rfl,h.2.2⟩

def Response (i t p : X) :=
  ∃ y a b, Reads r D.image p y ∧
    (∃ g, Reads r F.cuts i g ∧ Reads r g t a) ∧
    (∃ g, Reads r F.cuts i g ∧ Reads r g y b) ∧ D.Stronger i a b

theorem responseFormula : Formula₃ r F.Response := by
  intro Δ instScope i t p hi ht hp
  unfold Response
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have l := SlotVar.wk (SlotVar.wk (SlotVar.wk hi))
  exact .both (TypedPure.reads (.param D.image) (.wk (.wk (.wk hp))) (.wk (.wk .top)))
    (.both (Network.pathFormula (r := r) F.cuts l (.wk (.wk (.wk ht))) (.wk .top))
      (.both (Network.pathFormula (r := r) F.cuts l (.wk (.wk .top)) .top)
        (Network.pathFormula (r := r) D.orders l (.wk .top) .top)))

theorem response (p : P.Cond) : F.Response i.val t.val p.val ↔
    (F.side i).order.le ((F.into i).down t) ((F.into i).down (j p)) := by
  constructor
  · rintro ⟨y,a,b,h,k,l,g,e,z⟩
    rw [← (F.image p y).mp h] at l
    rw [← (F.trim i t a).mp k,← (F.trim i (j p) b).mp l,
      ((F.route i).order g).mp e] at z
    exact z
  exact fun h => ⟨_,_,_,(F.image p _).mpr rfl,(F.trim i t _).mpr rfl,
    (F.trim i (j p) _).mpr rfl,_,((F.route i).order _).mpr rfl,h⟩

def Test (q i : X) :=
  ∀ t p, r t L.base → r p P.base → F.Demand q t p → F.Response i t p

theorem testPure (q : X) : TypedPure r id (F.Test q) := by
  unfold Test
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.mem (.wk .top) (.param L.base))
    (.imp (.mem .top (.param P.base))
      (.imp (F.demandFormula q (.wk .top) .top)
        (F.responseFormula (.wk (.wk .root)) (.wk .top) .top)))

theorem internal (S : Sets r) (q : L.Cond) :
    (modelIndex tail S.foundation).internal (F.Compare q) := by
  apply internalOfPure tail S.foundation S.sep (F.testPure q.val)
  intro i
  constructor
  · intro h t p mt mp d
    exact (F.response (i := i) (t := ⟨t,mt⟩) ⟨p,mp⟩).mpr
      (h _ _ ((F.demand (q := q) (t := ⟨t,mt⟩) ⟨p,mp⟩).mp d))
  intro h t p d
  exact (F.response (i := i) (t := t) p).mp
    (h t.val p.val t.property p.property ((F.demand (q := q) (t := t) p).mpr d))

end Ladder
#print axioms Ladder.internal
end LTF.CHOICE.Lift

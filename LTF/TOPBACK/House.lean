import LTF.TOP3.Separator
import LTF.TOP2.LanguageSeparation
import LTF.H6.Rank

/-! Fixed set formulas suffice for the rank construction. No rank
function, replacement scheme or external well-order is required here. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}


structure House (r : X → X → Prop) : Prop where
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  empty : ∃ z, ∀ x, ¬ r x z
  put : Critical.Adjoin r
  min : ∀ a, (∃ z, r z a) → ∃ y, r y a ∧ ∀ z, r z y → ¬ r z a
  cut : ∀ p, B.Valid r (B.ZAx.sep p).form

def Reflects (r : X → X → Prop) (V : X) :=
  ∀ (p : B.Fm) (θ : Nat → X), (∀ i, r (θ i) V) →
    (∃ z, Holds r (setAt θ 0 z) p) → ∃ z, r z V ∧ Holds r (setAt θ 0 z) p

structure Zone (r : X → X → Prop) (V : X) : Prop where
  down : G.Closed r V
  full : ∀ y, r y V → ∀ x, SubsetOf r x y → r x V
  tv : Reflects r V

namespace House
variable (g : House r)
include g

theorem slice (p : B.Fm) (θ : Nat → X) {P : X → Prop}
    (view : ∀ z, Holds r (setAt θ 0 z) p ↔ P z) : G.Slice r P := by
  intro a
  obtain ⟨s,hs⟩ := TOP2.separate (g.cut p) θ a
  exact ⟨s,fun z => (hs z).trans (and_congr Iff.rfl (view z))⟩

theorem diff (a b : X) : G.Row r (fun x => r x a ∧ ¬ r x b) :=
  TOP2.separate (g.cut (.neg (.mem 0 1))) (fun _ => b) a

theorem two (x y : X) : ∃ w, G.Double r x y w := by
  obtain ⟨z,empty⟩ := g.empty
  obtain ⟨a,ha⟩ := g.put z x
  obtain ⟨b,hb⟩ := g.put a y
  refine ⟨b,fun t => ?_⟩
  rw [hb,ha]
  exact or_congr ⟨fun h => h.resolve_left (empty t),Or.inr⟩ Iff.rfl

theorem pairs (x y : X) : ∃ w, Pair r w x y := by
  obtain ⟨a,ha⟩ := g.two x x
  obtain ⟨b,hb⟩ := g.two x y
  obtain ⟨w,hw⟩ := g.two a b
  exact ⟨w,a,b,ha,hb,hw⟩

theorem ir (a : X) : ¬ r a a := by
  obtain ⟨s,hs⟩ := g.two a a
  have mem := (hs a).mpr (.inl rfl)
  obtain ⟨x,hx,h⟩ := g.min s ⟨a,mem⟩
  have eq := ((hs x).mp hx).elim id id
  rw [eq] at h
  exact fun aa => h a aa mem

theorem gap (cl : G.Closed r a) (bad : ¬ SubsetOf r a b) :
    ∃ x, r x a ∧ ¬ r x b ∧ SubsetOf r x b := by
  obtain ⟨s,hs⟩ := g.diff a b
  have ne : ∃ x, r x s := by
    apply Classical.byContradiction
    intro no
    exact bad (fun x hx => Classical.byContradiction
      (fun out => no ⟨x,(hs x).mpr ⟨hx,out⟩⟩))
  obtain ⟨x,hx,first⟩ := g.min s ne
  obtain ⟨xa,xb⟩ := (hs x).mp hx
  refine ⟨x,xa,xb,fun y hy => ?_⟩
  exact Classical.byContradiction
    (fun yb => first y hy ((hs y).mpr ⟨cl x xa y hy,yb⟩))

theorem initial (ord : G.Ordinal r b) (cl : G.Closed r a) (sub : SubsetOf r a b) :
    a = b ∨ r a b := by
  by_cases rev : SubsetOf r b a
  · exact .inl (g.ext a b (fun z => ⟨sub z,rev z⟩))
  obtain ⟨x,xb,xa,low⟩ := g.gap ord.1 rev
  have eq : a = x := by
    apply g.ext
    intro z
    refine ⟨fun za => ?_,low z⟩
    rcases ord.2.2 z x (sub z za) xb with e|zx|xz
    · exact (xa (e ▸ za)).elim
    · exact zx
    exact (xa (cl z za x xz)).elim
  exact .inr (eq.symm ▸ xb)

theorem compare (ha : G.Ordinal r a) (hb : G.Ordinal r b) :
    a = b ∨ r a b ∨ r b a := by
  by_cases sub : SubsetOf r a b
  · exact (g.initial hb ha.1 sub).imp_right Or.inl
  obtain ⟨x,xa,xb,low⟩ := g.gap ha.1 sub
  rcases g.initial hb (ha.2.1 x xa) low with e | h
  · exact .inr (.inr (e ▸ xa))
  exact (xb h).elim

theorem ordinals (V : X) : ∃ l, Cut r V l := by
  refine g.slice (ordinal (m := 1) 0).body (fun _ => V)
    (P := G.Ordinal r) (fun x => ?_) V
  exact (Critical.holds_ordinal (r := r) (θ := setAt (fun _ => V) 0 x)
    (m := 1) 0).trans (Separator.ordinal_eq x)

end House

theorem Reflects.find (h : Reflects r V) (p : B.Fm) (θ : Nat → X)
    (old : ∀ i, r (θ i) V) {P : X → Prop}
    (view : ∀ z, Holds r (setAt θ 0 z) p ↔ P z)
    (has : ∃ z, P z) : ∃ z, r z V ∧ P z := by
  obtain ⟨z,hz⟩ := has
  obtain ⟨y,hy,hit⟩ := h p θ old ⟨z,(view z).mpr hz⟩
  exact ⟨y,hy,(view y).mp hit⟩

theorem closedSucc (cl : G.Closed r i) (s : B.IsSucc r i j) : G.Closed r j := by
  intro x hx y hy
  apply (s y).mpr
  apply Or.inl
  rcases (s x).mp hx with q|rfl
  · exact cl x q y hy
  exact hy

theorem ordinalSucc (h : G.Ordinal r i) (s : B.IsSucc r i j) : G.Ordinal r j := by
  refine ⟨closedSucc h.1 s,?_,?_⟩
  · intro x hx
    rcases (s x).mp hx with q|rfl
    · exact h.2.1 x q
    exact h.1
  intro x y hx hy
  rcases (s x).mp hx with a|rfl <;> rcases (s y).mp hy with b|rfl
  · exact h.2.2 x y a b
  · exact .inr (.inl a)
  · exact .inr (.inr b)
  · exact .inl rfl

#print axioms House.compare
#print axioms House.ordinals
end LTF.TOPBACK

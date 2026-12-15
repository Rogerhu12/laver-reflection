import LTF.CHOICE.Scope
import LTF.CHOICE.TapeSegment
import LTF.CHOICE.CollapsePure
import LTF.DESCENT.Image

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open LTF.CHOICE
open TOP2.Update (IsUpdate)
variable {Γ : Type} [Scope X Γ]

theorem updatePure {s x t : Γ → X} (n A i : X)
    (a : SlotVar id s) (b : SlotVar id x) (c : SlotVar id t) :
    TypedPure r id (fun z => IsUpdate r n A (s z) i (x z) (t z)) := by
  unfold IsUpdate
  simp only [← TOP2.mapsTo_iff]
  apply TypedPure.both (Collapse.mapsPure c (.param n) (.param A))
  apply TypedPure.both _ (TypedPure.reads c (.param i) b)
  unfold TOP2.AgreesOff
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.both (.neg (.eq (.wk .top) (.param i)))
    (TypedPure.reads (.wk (.wk a)) (.wk .top) .top))
    (TypedPure.reads (.wk (.wk c)) (.wk .top) .top)

variable {D} {A F T s t : X} {x₀ : {x // r x A}} {p n e i : M}

theorem Lists.write (l : D.Lists A x₀ n e s) (i : M) (x : {z // r z A}) (h : lt i n) :
    ∃ t, IsUpdate r (D.label n) A s (D.label i) x.val t ∧
      D.Lists A x₀ n ((D.names A x₀).put e i x) t := by
  obtain ⟨t,b⟩ := D.listed A x₀ n ((D.names A x₀).put e i x)
  have g := b.2 i h
  rw [(D.names A x₀).here] at g
  exact ⟨t,⟨(TOP2.mapsTo_iff ..).mp b.1,l.off x b,g⟩,b⟩

theorem Lists.ofWrite (l : D.Lists A x₀ n e s) (h : lt i n) {x : {z // r z A}}
    (u : IsUpdate r (D.label n) A s (D.label i) x.val t) :
    D.Lists A x₀ n ((D.names A x₀).put e i x) t := by
  have m := (TOP2.mapsTo_iff ..).mpr u.1
  obtain ⟨y,g⟩ := l.update h m u.2.1
  have v := g.2 i h
  rw [(D.names A x₀).here] at v
  have eq : y = x := Subtype.ext (Collapse.single m v u.2.2)
  rwa [eq] at g

theorem Frame.read (f : D.Frame A n F T) (l : D.Lists A x₀ n e s)
    (w : LA2.Checker.WF p) (h : le p n) :
    (D.world A x₀).holds p e ↔ Reads r T (D.tree p) s :=
  (D.holdsAt A x₀ w e).trans (((D.correct A x₀ w) n h F T f).2 e s l).symm

variable (D A x₀)

theorem expressTest (w : LA2.Checker.WF p) (e : M) :
    ∃ P, TypedPure r id P ∧ ∀ x : {z // r z A}, (D.world A x₀).test p e x ↔ P x.val := by
  let n := S p
  have h : lt (num 0) n := lt_succ.mpr (zero_le p)
  obtain ⟨F,T,f⟩ := D.frames A n
  obtain ⟨s,l⟩ := D.listed A x₀ n e
  refine ⟨fun x => ∃ t, IsUpdate r (D.label n) A s (D.label (num 0)) x t ∧
    Reads r T (D.tree p) t,?_,?_⟩
  · apply TypedPure.ex
    exact .both (updatePure _ _ _ (.param s) (.wk .root) .top)
      (TypedPure.reads (.param T) (.param _) .top)
  intro x
  constructor
  · intro g
    obtain ⟨t,u,b⟩ := l.write _ x h
    exact ⟨t,u,(f.read b w (le_of_lt (lt_succ_self p))).mp g⟩
  rintro ⟨t,u,g⟩
  exact (f.read (l.ofWrite h (x := x) u) w (le_of_lt (lt_succ_self p))).mpr g

theorem expressBinary (w : LA2.Checker.WF p) (e : M) :
    ∃ R, Collapse.Formula r R ∧ ∀ x y : {z // r z A},
      (D.world A x₀).binary p e x y ↔ R x.val y.val := by
  let n := S (S p)
  have h : lt (num 0) n := lt_succ.mpr (zero_le _)
  have j : lt (num 1) n := by
    rw [numeral 0]
    exact lt_succ.mpr (succ_le_of_lt (lt_succ.mpr (zero_le _)))
  have bnd : le p n := le_of_lt (lt_trans (lt_succ_self p) (lt_succ_self _))
  obtain ⟨F,T,f⟩ := D.frames A n
  obtain ⟨s,l⟩ := D.listed A x₀ n e
  refine ⟨fun x y => ∃ t u, IsUpdate r (D.label n) A s (D.label (num 0)) x t ∧
    IsUpdate r (D.label n) A t (D.label (num 1)) y u ∧ Reads r T (D.tree p) u,?_,?_⟩
  · intro Γ instScope x y hx hy
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (updatePure _ _ _ (.param s) (.wk (.wk hx)) (.wk .top))
      (.both (updatePure _ _ _ (.wk .top) (.wk (.wk hy)) .top)
        (TypedPure.reads (.param T) (.param _) .top))
  intro x y
  constructor
  · intro g
    obtain ⟨t,u,b⟩ := l.write _ x h
    obtain ⟨v,d,k⟩ := b.write _ y j
    exact ⟨t,v,u,d,(f.read k w bnd).mp g⟩
  rintro ⟨t,v,u,d,g⟩
  have b := l.ofWrite h (x := x) u
  exact (f.read (b.ofWrite j (x := y) d) w bnd).mpr g

#print axioms expressBinary
end LTF.CHOICE.TapeModel.Data

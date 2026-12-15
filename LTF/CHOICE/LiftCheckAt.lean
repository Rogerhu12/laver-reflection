import LTF.CHOICE.Scope
import LTF.CHOICE.LiftTrim

/-! A pure ground predicate for forcing that one coordinate extends
another. Support need not be monotone when an explicitly named value
is forced to be empty. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

abbrev duo (X : Type) : Panel X (X × X) := (Panel.single X).add

theorem subsetFormula (r : X → X → Prop) :
    Uniform r (duo X) (fun C e => ∀ z, C.mem z (C.eval e.1) → C.mem z (C.eval e.2)) := by
  apply Uniform.all
  exact (Uniform.mem (duo X).first (Uniform.old (Panel.single X).first)).imp
    (Uniform.mem (duo X).first (Uniform.old (Uniform.old Panel.root)))

def At (D : Network P) (e : X) (R : X → X → X × X → X → Prop) (i x y : X) :=
  ∃ t b g m, Trim r i x t ∧ Reads r D.bases i b ∧ Reads r D.orders i g ∧
    Default r e x i m ∧ ∀ n, Reads r y i n → R b g (n,m) t

theorem atFormula (D : Network P) (e : X) {R : X → X → X × X → X → Prop}
    (dp : ∀ {Δ : Type} [Scope X Δ] {d g p : Δ → X} {f : Δ → X × X}, SlotVar id d → SlotVar id g →
      (duo X).allows f → SlotVar id p → TypedPure r id (fun z => R (d z) (g z) (f z) (p z))) :
    Formula₃ r (At D e R) := by
  intro Δ instScope i x y hi hx hy
  unfold At
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have a := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hi)))
  have b := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hx)))
  have c := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hy)))
  apply TypedPure.both (trimFormula r a b (.wk (.wk (.wk .top))))
  apply TypedPure.both (TypedPure.reads (.param D.bases) a (.wk (.wk .top)))
  apply TypedPure.both (TypedPure.reads (.param D.orders) a (.wk .top))
  apply TypedPure.both (defaultFormula r e b a .top)
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk c) (.wk a) .top)
  exact dp (Δ := X × X × X × X × X × Δ) (f := fun z : X × X × X × X × X × Δ => (z.1,z.2.1)) (.wk (.wk (.wk .top)))
    (.wk (.wk .top)) ⟨.top,.wk .top⟩ (.wk (.wk (.wk (.wk .top))))

def Extends (Q : Poset r) (p : Q.Cond) (i x y : X) :=
  ∀ {H : Q.Cond → Prop} (C : Q.Context H), H p → ∀ n, Reads r y i n →
    ∀ z, C.mem z (C.eval n) → ∃ m, Reads r x i m ∧ C.mem z (C.eval m)

def Tests (D : Network P) (R : X → X → X → Prop) :=
  ∀ {i x y : X} {Q : Poset r} {p : Q.Cond},
    (∀ b, Reads r D.bases i b ↔ b = Q.base) →
    (∀ g, Reads r D.orders i g ↔ g = Q.graph) →
    Trim r i x p.val → (∀ a b, Reads r x i a → Reads r x i b → a = b) →
    (R i x y ↔ Extends Q p i x y)

theorem tests (S : Sets r) (w : Rich r) (D : Network P) (seed : X) :
    ∃ R, Formula₃ r R ∧ Tests D R := by
  obtain ⟨R,d,h⟩ := (subsetFormula r).relative S w
  obtain ⟨e,g⟩ := S.sep (fun z => z ≠ z) (.neg (.eq .root .root)) seed
  have empty (z : X) (m : r z e) : False := ((g z).mp m).2 rfl
  refine ⟨At D e R,atFormula D e d,?_⟩
  intro i x y Q p b o a one
  constructor
  · rintro ⟨t,u,v,m,k,l,j,q,f⟩ H C hp n s z c
    rw [k.unique S a,(b u).mp l,(o v).mp j] at f
    exact (q.member C empty one z).mp ((h Q (n,m) p).mp (f n s) C hp z c)
  intro l
  obtain ⟨m,q⟩ := defaultExists r e x i
  refine ⟨_,_,_,m,a,(b _).mpr rfl,(o _).mpr rfl,q,?_⟩
  intro n f
  apply (h Q (n,m) p).mpr
  intro H C hp z c
  exact (q.member C empty one z).mpr (l C hp n f z c)

end Stock
#print axioms Stock.tests
end LTF.CHOICE.Lift

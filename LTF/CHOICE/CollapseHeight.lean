import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSmall

/-! Definable predicates comparing two level tables. One is the
table in the quotient. The other is the old table of name bounds. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d V J i A : X}

def AtHeight (r : X → X → Prop) (J i x : X) := ∃ B, Reads r J i B ∧ r x B

def NamedAt (r : X → X → Prop) (F T i x : X) :=
  ∃ z, AtHeight r F i z ∧ Reads r T z x

def Covered (r : X → X → Prop) (F T J i b : X) :=
  ∀ x, AtHeight r J i x → NamedAt r F T b x

def Ranked (r : X → X → Prop) (F T J i : X) :=
  ∀ x, NamedAt r F T i x → AtHeight r J i x

theorem atHeightDef (r : X → X → Prop) (J : X) : Formula r (AtHeight r J) := by
  intro Γ instScope i x hi hx
  unfold AtHeight
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param J) (.wk hi) .top) (.mem (.wk hx) .top)

theorem namedAtDef (r : X → X → Prop) (F T : X) : Formula r (NamedAt r F T) := by
  intro Γ instScope i x hi hx
  unfold NamedAt
  apply TypedPure.ex
  exact .both (atHeightDef r F (.wk hi) .top) (TypedPure.reads (.param T) .top (.wk hx))

theorem coveredDef (r : X → X → Prop) (F T J : X) : Formula r (Covered r F T J) := by
  intro Γ instScope i b hi hb
  unfold Covered
  apply TypedPure.all
  exact .imp (atHeightDef r J (.wk hi) .top) (namedAtDef r F T (.wk hb) .top)

theorem rankedPure (r : X → X → Prop) (F T J : X) : TypedPure r id (Ranked r F T J) := by
  unfold Ranked
  apply TypedPure.all
  exact .imp (namedAtDef r F T (.wk .root) .top) (atHeightDef r J (.wk .root) .top)

theorem Levels.atHeight (h : Levels r d V J) (l : r i d ∨ i = d) (a : Reads r J i A)
    (x : X) : AtHeight r J i x ↔ r x A := by
  refine ⟨?_,fun m => ⟨A,a,m⟩⟩
  rintro ⟨B,b,m⟩
  exact h.unique i l B A b a ▸ m

theorem Levels.openHeight (h : Levels r d V J) {x : X}
    (m : AtHeight r J i x) : ∃ j, r j i ∧ ∀ z, r z x → AtHeight r J j z := by
  obtain ⟨B,b,mx⟩ := m
  obtain ⟨j,A,mj,a,s⟩ := (h.rule _ _ b _).mp mx
  exact ⟨j,mj,fun z mz => ⟨A,a,s z mz⟩⟩

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d V F i A : X} {T : C.Universe}

def Table (V : X) (T : C.Universe) :=
  ∀ u x, Reads C.mem T u x ↔ ∃ a, r a V ∧ C.check B a = u ∧ C.eval a = x

theorem namedAt (h : Levels r d V F) (ord : Ordinal r d)
    (tab : C.Table B V T) (l : r i d ∨ i = d) (a : Reads r F i A) (x : C.Universe) :
    NamedAt C.mem (C.check B F) T (C.check B i) x ↔ C.Inside A x := by
  constructor
  · rintro ⟨z,⟨W,e,m⟩,k⟩
    obtain ⟨b,_,rfl,q⟩ := (tab _ _).mp k
    obtain ⟨j,U,eq,rfl,p⟩ := oldEntry (C.initial B) e
    rw [C.checkInject B j i eq] at p
    rw [h.unique _ l _ _ p a] at m
    exact ⟨b,((C.initial B).edge _ _).mpr m,q⟩
  rintro ⟨b,mb,q⟩
  have mv : r b V := by
    rcases l with l|rfl
    · exact h.mono ord.1 l a h.atEnd b mb
    exact h.unique _ (.inr rfl) _ _ a h.atEnd ▸ mb
  exact ⟨C.check B b,⟨_,(C.initial B).read_up a,((C.initial B).edge _ _).mp mb⟩,
    (tab _ _).mpr ⟨b,mv,rfl,q⟩⟩

#print axioms namedAt
end LTF.CHOICE.Poset.Context

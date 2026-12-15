import LTF.CHOICE.Scope
import LTF.CHOICE.CompareNames
import LTF.CHOICE.CollapseRegular

/-! Canonical names for a uniformly bounded family of formulas.
The exact set of ordered pairs is fixed by separation. Its uniqueness
allows assembly of the complete graph by one further separation. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {R : X → X → X → Prop}

def Entries (r : X → X → Prop) (R : X → X → X → Prop) (i z : X) :=
  ∃ p a, R i p a ∧ OP r a p z

def ExactName (r : X → X → Prop) (R : X → X → X → Prop) (i c : X) :=
  ∀ z, r z c ↔ Entries r R i z

theorem entriesFormula (d : Formula₃ r R) : Formula r (Entries r R) := by
  intro Δ instScope i z hi hz
  unfold Entries
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (d (.wk (.wk hi)) (.wk .top) .top) (TypedPure.op .top (.wk .top) (.wk (.wk hz)))

theorem exactFormula (d : Formula₃ r R) : Formula r (ExactName r R) := by
  intro Δ instScope i c hi hc
  unfold ExactName
  apply TypedPure.all
  exact .iff' (.mem .top (.wk hc)) (entriesFormula d (.wk hi) .top)

theorem ExactName.read (e : ExactName r R i c) (s : Rows r) :
    Reads r c a p ↔ R i p a := by
  constructor
  · rintro ⟨z,m,h⟩
    obtain ⟨p',a',k,q⟩ := (e z).mp m
    obtain ⟨rfl,rfl⟩ := op_unique h q
    exact k
  intro k
  obtain ⟨z,h⟩ := s.op a p
  exact ⟨z,(e z).mpr ⟨p,a,k,h⟩,h⟩

theorem ExactName.unique (s : Sets r) (e : ExactName r R i c) (h : ExactName r R i b) :
    c = b := s.ext c b (fun z => (e z).trans (h z).symm)

theorem ExactName.active (s : Rows r) (P : Poset r) (e : ExactName r R i c)
    (good : r p P.base)
    (stable : ∀ q, r q P.base → P.Below p q → R i q a → R i p a) :
    P.Active c p a ↔ R i p a := by
  constructor
  · rintro ⟨q,g,h,l⟩
    exact stable q g ⟨good,l⟩ ((e.read s).mp h)
  exact fun h => ⟨p,good,(e.read s).mpr h,P.refl p good⟩

def Packet (r : X → X → Prop) (R : X → X → X → Prop) (u f : X) :=
  (∀ z, r z f → ∃ i c, r i u ∧ OP r i c z) ∧
  (∀ i, r i u → ∃ c, Reads r f i c) ∧
  ∀ i c, Reads r f i c → r i u ∧ ExactName r R i c

theorem Packet.single (s : Sets r) (e : Packet r R u f)
    (a : Reads r f i b) (h : Reads r f i c) : b = c :=
  ExactName.unique s (e.2.2 _ _ a).2 (e.2.2 _ _ h).2

theorem packet (s : Sets r) (d : Formula₃ r R) (u t : X)
    (size : ∀ i, r i u → ∀ p a, R i p a → r p t ∧ r a t) :
    ∃ f, Packet r R u f := by
  obtain ⟨box,h⟩ := s.rows.box t
  obtain ⟨power,pow⟩ := s.power box
  have total (i : X) (active : r i u) : ∃ c, r c power ∧ ExactName r R i c := by
    obtain ⟨c,g⟩ := s.sep _ (entriesFormula d (.param i) .root) box
    refine ⟨c,(pow c).mpr (fun z a => ((g z).mp a).1),?_⟩
    intro z
    apply (g z).trans
    refine ⟨And.right,?_⟩
    intro e
    obtain ⟨p,a,m,op⟩ := e
    obtain ⟨hp,ha⟩ := size i active p a m
    obtain ⟨v,j,o⟩ := h a p ha hp
    exact ⟨(s.pairEq o op) ▸ j,p,a,m,op⟩
  obtain ⟨f,a,e⟩ := s.collect (exactFormula d) total
    (fun _ _ _ _ _ _ x y => ExactName.unique s x y)
  refine ⟨f,a.1,?_,?_⟩
  · intro i h
    obtain ⟨x,g,_⟩ := a.2.1 _ h
    exact ⟨x,g⟩
  intro i c h
  obtain ⟨v,_,q⟩ := (e i c).mp h
  exact ⟨v,q⟩

#print axioms packet
end LTF.CHOICE.Lift

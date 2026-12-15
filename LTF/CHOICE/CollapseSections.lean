import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSegment

/-! The outer DC problem takes entire internal solutions as its
values. The map of requested lengths need not be increasing. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K A B c a b h i f : X}

theorem solutionPure {Γ : Type} [Scope X Γ] {u v w g : Γ → X}
    (hu : SlotVar id u) (hv : SlotVar id v) (hw : SlotVar id w) (hg : SlotVar id g) :
    TypedPure r id (fun z => Solution r (u z) (v z) (Reads r (w z)) (g z)) := by
  unfold Solution Follows
  apply TypedPure.both (mapsPure hg hu hv)
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk hg)) (.wk .top) .top)
  apply TypedPure.ex
  exact .both (historyPure (.wk (.wk (.wk hg))) (.wk (.wk .top)) .top)
    (TypedPure.reads (.wk (.wk (.wk hw))) .top (.wk .top))

theorem compatibleFormula (r : X → X → Prop) : Formula r (Compatible r) := by
  intro Γ instScope g f hg hf
  unfold Compatible
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk hg))) (.wk (.wk .top)) (.wk .top))
    (.imp (TypedPure.reads (.wk (.wk (.wk hf))) (.wk (.wk .top)) .top) (.eq (.wk .top) .top))

theorem matchesFormula (r : X → X → Prop) : Formula r (Matches r) := by
  intro Γ instScope h f hh hf
  unfold Matches
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk hh)) (.wk .top) .top)
    (compatibleFormula r (.wk (.wk hf)) .top)

def SegmentRule (r : X → X → Prop) (K A B c t f : X) :=
  (∃ i a, MapsTo r t i B ∧ Reads r c i a ∧ Solution r a K (Reads r A) f) ∧
  Matches r t f

theorem segmentFormula (r : X → X → Prop) (K A B c : X) :
    Formula r (SegmentRule r K A B c) := by
  intro Γ instScope t f ht hf
  unfold SegmentRule
  apply TypedPure.both
  · apply TypedPure.ex
    apply TypedPure.ex
    exact .both (mapsPure (.wk (.wk ht)) (.wk .top) (.param B))
      (.both (TypedPure.reads (.param c) (.wk .top) .top)
        (solutionPure .top (.param K) (.param A) (.wk (.wk hf))))
  exact matchesFormula r ht hf

theorem segmentAt (S : Sets r) (ord : Ordinal r b)
    (s : Solution r b B (SegmentRule r K A B c) h) (e : Reads r h i f) :
    (∃ a, Reads r c i a ∧ Solution r a K (Reads r A) f) ∧
      ∀ j, r j i → ∀ g, Reads r h j g → Compatible r f g := by
  obtain ⟨t,p,⟨k,a,m,q,run⟩,same⟩ := s.2 i f e
  have eq := lengthEq S m (p.maps S.rows s.1 ord.1 (inDomain s.1 e))
  subst k
  exact ⟨⟨a,q,run⟩,fun j mj g l => same j g ((p.read S.rows).mpr ⟨mj,l⟩)⟩

theorem segments (S : Sets r) (ord : Ordinal r b) (mc : MapsTo r c a d)
    (s : Solution r b B (SegmentRule r K A B c) h) :
    Family r d K A h ∧ Together r h := by
  constructor
  · intro i f e
    obtain ⟨u,q,sol⟩ := (segmentAt S ord s e).1
    exact ⟨u,mc.2.2 i u q,sol⟩
  intro i j f g e q x y z l m
  rcases ord.2.2 i j (inDomain s.1 e) (inDomain s.1 q) with eq|ij|ji
  · subst j
    rw [single s.1 q e] at m
    obtain ⟨_,_,sol⟩ := (segmentAt S ord s e).1
    exact single sol.1 l m
  · exact ((segmentAt S ord s q).2 i ij f e x z y m l).symm
  exact (segmentAt S ord s e).2 j ji g q x y z l m

theorem DC.segments (outer : DC r a) (S : Sets r) (ord : Ordinal r d)
    (ma : r a d) (mc : MapsTo r c a d) (short : ∀ b, r b d → DC r b)
    (serial : Serial r d K (Reads r A)) :
    ∃ B h, Solution r a B (SegmentRule r K A B c) h := by
  obtain ⟨B,box⟩ := S.sequenceBox ord.1 K
  obtain ⟨z,mz,empty⟩ := S.zeroIndex ord ⟨a,ma⟩
  refine ⟨B,?_⟩
  apply outer.branch S (ord.down ma) (segmentFormula r K A B c)
    ⟨z,box z mz z (emptyMap empty K)⟩
  intro i mi h path
  obtain ⟨b,e,_⟩ := mc.2.1 i mi
  have mb := mc.2.2 i b e
  obtain ⟨old,agree⟩ := LTF.CHOICE.Collapse.segments S ((ord.down ma).down mi) mc path
  obtain ⟨f,sol,same⟩ := old.segment agree S ord mb (short b mb) serial
  exact ⟨f,box b mb f sol.1,⟨i,b,path.1,e,sol⟩,same⟩

#print axioms DC.segments
end LTF.CHOICE.Collapse

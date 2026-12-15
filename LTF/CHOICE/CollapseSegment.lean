import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBranch
import LTF.CHOICE.CollapseCompose
import LTF.CHOICE.CollapsePure

/-! Extend a compatible family of old solutions up to a prescribed
internal length. The new solution must agree with every old solution
where the domains overlap. No simultaneous choice of a covering
node at each index is needed. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K A h f a : X}

theorem lengthEq (S : Sets r) {b : X} (m : MapsTo r f a K) (n : MapsTo r f b K) :
    a = b := by
  apply S.ext
  intro i
  constructor
  · intro mi
    obtain ⟨_,e,_⟩ := m.2.1 i mi
    exact inDomain n e
  intro mi
  obtain ⟨_,e,_⟩ := n.2.1 i mi
  exact inDomain m e

theorem Sets.zeroIndex (S : Sets r) (ord : Ordinal r d) (ne : ∃ i, r i d) :
    ∃ z, r z d ∧ EmptyAt r z := by
  obtain ⟨i,mi⟩ := ne
  obtain ⟨z,mz,_,first⟩ :=
    S.least (P := fun x => x = x) (.eq .root .root) ord.1 ⟨i,mi,rfl⟩
  exact ⟨z,mz,fun y m => first y m rfl⟩

theorem emptyMap {z : X} (e : EmptyAt r z) (K : X) : MapsTo r z z K :=
  ⟨fun p m => (e p m).elim,fun p m => (e p m).elim,
    fun _ _ ⟨p,m,_⟩ => (e p m).elim⟩

def Family (r : X → X → Prop) (d K A h : X) :=
  ∀ i f, Reads r h i f → ∃ a, r a d ∧ Solution r a K (Reads r A) f

def Matches (r : X → X → Prop) (h f : X) :=
  ∀ i g, Reads r h i g → Compatible r f g

def Constrained (r : X → X → Prop) (K A h t x : X) :=
  Reads r A t x ∧
    ∀ k, MapsTo r t k K → ∀ i g, Reads r h i g → ∀ y, Reads r g k y → x = y

theorem constrainedFormula (r : X → X → Prop) (K A h : X) :
    Formula r (Constrained r K A h) := by
  intro Γ instScope t x ht hx
  unfold Constrained
  apply TypedPure.both (TypedPure.reads (.param A) ht hx)
  apply TypedPure.all
  apply TypedPure.imp (mapsPure (.wk ht) .top (.param K))
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.param h) (.wk .top) .top)
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk .top) (.wk (.wk (.wk .top))) .top)
    (.eq (.wk (.wk (.wk (.wk hx)))) .top)

theorem constrainedMatches (rows : Rows r) (ord : Ordinal r a)
    (p : Solution r a K (Constrained r K A h) f) : Matches r h f := by
  intro i g e k x y q u
  obtain ⟨t,hist,_,ok⟩ := p.2 k x q
  exact ok k (hist.maps rows p.1 ord.1 (inDomain p.1 q)) i g e y u

theorem Family.segment (old : Family r d K A h) (agree : Together r h)
    (S : Sets r) (ord : Ordinal r d) (ma : r a d) (dc : DC r a)
    (serial : Serial r d K (Reads r A)) :
    ∃ f, Solution r a K (Reads r A) f ∧ Matches r h f := by
  obtain ⟨z,mz,ez⟩ := S.zeroIndex ord ⟨a,ma⟩
  obtain ⟨u,mu,_⟩ := serial z mz z (emptyMap ez K)
  have step : ∀ k, r k a → ∀ t, Solution r k K (Constrained r K A h) t →
      ∃ x, r x K ∧ Constrained r K A h t x := by
    intro k mk t q
    have kd := ord.1 a ma k mk
    by_cases used : ∃ i g y, Reads r h i g ∧ Reads r g k y
    · obtain ⟨i,g,y,e,p⟩ := used
      obtain ⟨b,mb,m,rule⟩ := old i g e
      have matchG := constrainedMatches S.rows (ord.down kd) q i g e
      have hist : History r g k t := by
        apply S.isHistory q.1 m
        intro j x tx
        have jb := ord.2.1 b mb k (inDomain m p) j (inDomain q.1 tx)
        obtain ⟨w,gw,_⟩ := m.2.1 j jb
        exact (matchG j x w tx gw).symm ▸ gw
      obtain ⟨v,hv,allowed⟩ := rule k y p
      have eq := S.ext v t (fun l => (hv l).trans (hist l).symm)
      subst v
      refine ⟨y,m.2.2 _ _ p,allowed,?_⟩
      intro j n l w r' x hit
      rw [lengthEq S n q.1] at hit
      exact agree i l g w e r' k y x p hit
    obtain ⟨x,mx,hx⟩ := serial k kd t q.1
    refine ⟨x,mx,hx,?_⟩
    intro j n i g e y hit
    rw [lengthEq S n q.1] at hit
    exact (used ⟨i,g,y,e,hit⟩).elim
  obtain ⟨f,s⟩ := dc.branch S (ord.down ma) (constrainedFormula r K A h) ⟨u,mu⟩ step
  refine ⟨f,⟨s.1,?_⟩,constrainedMatches S.rows (ord.down ma) s⟩
  intro i x e
  obtain ⟨t,p,k,_⟩ := s.2 i x e
  exact ⟨t,p,k⟩

#print axioms Family.segment
end LTF.CHOICE.Collapse

import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseAgreement

/-! The maximal deterministic history fills the ordinal or stops
at an actual first index with no successor allowed by the rule. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {d K i x f : X}

theorem Sets.fullHistory (S : Sets r) (m : MapsTo r f i K) : History r f i f := by
  intro p
  constructor
  · intro hp
    obtain ⟨j,y,l,op⟩ := m.1 p hp
    exact ⟨j,y,l,⟨p,hp,op⟩,op⟩
  rintro ⟨j,y,_,⟨q,mq,pair⟩,op⟩
  exact S.pairEq pair op ▸ mq

theorem Path.extend (p : Path r R d K f) (S : Sets r) (ord : Ordinal r d)
    (mi : r i d) (m : MapsTo r f i K) (mx : r x K) (allow : R f x) :
    ∃ g, Path r R d K g ∧ Reads r g i x := by
  obtain ⟨z,op⟩ := S.rows.op i x
  obtain ⟨t,ht⟩ := S.rows.two z z
  obtain ⟨g,hg⟩ := S.rows.join f t
  have mem (q) : r q g ↔ r q f ∨ q = z :=
    (hg q).trans (or_congr Iff.rfl ((ht q).trans ⟨fun h => h.elim id id,Or.inl⟩))
  have read (j y) : Reads r g j y ↔ Reads r f j y ∨ j = i ∧ y = x := by
    constructor
    · rintro ⟨q,e,k⟩
      rcases (mem q).mp e with l|rfl
      · exact .inl ⟨q,l,k⟩
      exact .inr (op_unique k op)
    rintro (⟨q,e,k⟩|⟨rfl,rfl⟩)
    · exact ⟨q,(mem q).mpr (.inl e),k⟩
    exact ⟨z,(mem z).mpr (.inr rfl),op⟩
  have same (j) (mj : r j i) (y) : Reads r f j y ↔ Reads r g j y := by
    apply Iff.intro (fun e => (read j y).mpr (.inl e))
    intro e
    rcases (read j y).mp e with l|⟨rfl,_⟩
    · exact l
    exact (S.irrefl _ mj).elim
  refine ⟨g,⟨?_,?_,?_,?_⟩,(read i x).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro q mq
    rcases (mem q).mp mq with l|rfl
    · exact p.1 q l
    exact ⟨i,x,mi,mx,op⟩
  · intro j y w e l
    rcases (read j y).mp e with h|⟨rfl,rfl⟩
    · exact single m h ((same j (inDomain m h) w).mpr l)
    rcases (read _ w).mp l with h|⟨_,rfl⟩
    · exact (S.irrefl _ (inDomain m h)).elim
    exact rfl
  · intro j y e k mk
    have low : r k i := by
      rcases (read j y).mp e with l|⟨eq,_⟩
      · exact ord.2.1 i mi j (inDomain m l) k mk
      exact eq ▸ mk
    obtain ⟨w,a,_⟩ := m.2.1 k low
    exact ⟨w,(same k low w).mp a⟩
  intro j y e
  rcases (read j y).mp e with l|⟨rfl,rfl⟩
  · obtain ⟨q,h,a⟩ := p.2.2.2 j y l
    exact ⟨q,h.change (fun k mk => same k (ord.2.1 i mi j (inDomain m l) k mk)),a⟩
  exact ⟨f,(S.fullHistory m).change same,allow⟩

theorem Sets.recursion (S : Sets r) (ord : Ordinal r d) (dp : Formula r R)
    (one : Determinate R) (K : X) :
    ∃ f, Follows r R f ∧ (MapsTo r f d K ∨
      ∃ i, r i d ∧ MapsTo r f i K ∧ ∀ x, r x K → ¬ R f x) := by
  obtain ⟨f,p,allPaths⟩ := S.longest ord dp one K
  refine ⟨f,p.2.2.2,?_⟩
  by_cases full : ∀ i, r i d → ∃ x, Reads r f i x
  · exact .inl (p.maps fun i => ⟨full i,fun ⟨_,e⟩ => (p.typed e).1⟩)
  have pureGap : TypedPure r id (fun i => ¬ ∃ x, Reads r f i x) := by
    apply TypedPure.neg
    apply TypedPure.ex
    exact TypedPure.reads (.param f) (.wk .root) .top
  have gap : ∃ i, r i d ∧ ¬ ∃ x, Reads r f i x := by
    apply Classical.byContradiction
    exact fun h => full (fun i mi => Classical.byContradiction (fun n => h ⟨i,mi,n⟩))
  obtain ⟨i,mi,miss,first⟩ := S.least pureGap ord.1 gap
  have m : MapsTo r f i K := by
    apply p.maps
    intro j
    constructor
    · exact fun mj => Classical.byContradiction (first j mj)
    rintro ⟨x,e⟩
    rcases ord.2.2 j i (p.typed e).1 mi with eq|l|l
    · exact (miss ⟨x,eq ▸ e⟩).elim
    · exact l
    exact (miss (p.2.2.1 j x e i l)).elim
  refine .inr ⟨i,mi,m,?_⟩
  intro x mx allow
  obtain ⟨g,q,z,hz,op⟩ := p.extend S ord mi m mx allow
  exact miss ⟨x,z,allPaths g q z hz,op⟩

#print axioms Sets.recursion
end LTF.CHOICE.Collapse

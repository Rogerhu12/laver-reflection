import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseCompose
import LTF.CHOICE.CollapseBranch

/-! Applying a fixed table to every entry of a history is functorial
for restrictions.  The resulting history is definable internally. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d V E G f t h h' i y K A : X}

def Image (r : X → X → Prop) (G t h : X) :=
  ∀ p, r p h ↔ ∃ i y, Composition r t G i y ∧ OP r i y p

theorem imagePure {Γ : Type} [Scope X Γ] {u v : Γ → X} (G : X) (hu : SlotVar id u) (hv : SlotVar id v) :
    TypedPure r id (fun z => Image r G (u z) (v z)) := by
  unfold Image Composition
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hv))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (TypedPure.reads (.wk (.wk (.wk (.wk hu)))) (.wk (.wk .top)) .top)
      (TypedPure.reads (.param G) .top (.wk .top))
  exact TypedPure.op (.wk .top) .top (.wk (.wk .top))

theorem Image.unique (a : Image r G t h) (S : Sets r) (b : Image r G t h') : h = h' :=
  S.ext h h' (fun p => (a p).trans (b p).symm)

theorem Image.read (a : Image r G t h) (rows : Rows r) :
    Reads r h i y ↔ Composition r t G i y := by
  constructor
  · rintro ⟨p,m,o⟩
    obtain ⟨j,z,e,q⟩ := (a p).mp m
    obtain ⟨rfl,rfl⟩ := op_unique o q
    exact e
  intro e
  obtain ⟨p,o⟩ := rows.op i y
  exact ⟨p,(a p).mpr ⟨i,y,e,o⟩,o⟩

theorem Sets.image (S : Sets r) (m : MapsTo r f d V) (n : MapsTo r G V E) :
    ∃ h, MapsTo r h d E ∧ Image r G f h := by
  obtain ⟨h,mh,comp⟩ := S.compose m n
  refine ⟨h,mh,?_⟩
  intro p
  constructor
  · intro mp
    obtain ⟨j,z,mj,o⟩ := mh.1 p mp
    obtain ⟨x,e,_⟩ := m.2.1 j mj
    obtain ⟨y,q,_⟩ := n.2.1 x (m.2.2 _ _ e)
    have he : Reads r h j z := ⟨p,mp,o⟩
    obtain rfl := single mh he (comp j x y e q)
    exact ⟨j,_,⟨x,e,q⟩,o⟩
  rintro ⟨j,y,⟨x,e,q⟩,o⟩
  obtain ⟨p',mp',o'⟩ := comp j x y e q
  exact S.pairEq o' o ▸ mp'

theorem Image.history (a : Image r G f h) (S : Sets r) (u : History r f i t) :
    ∃ w, History r h i w ∧ Image r G t w := by
  obtain ⟨w,q⟩ := S.history h i
  refine ⟨w,q,?_⟩
  intro p
  apply (q p).trans
  constructor
  · rintro ⟨j,z,m,e,o⟩
    obtain ⟨x,b,c⟩ := (a.read S.rows).mp e
    exact ⟨j,z,⟨x,(u.read S.rows).mpr ⟨m,b⟩,c⟩,o⟩
  rintro ⟨j,z,⟨x,b,c⟩,o⟩
  obtain ⟨m,e⟩ := (u.read S.rows).mp b
  exact ⟨j,z,m,(a.read S.rows).mpr ⟨x,e,c⟩,o⟩

def Legal (r : X → X → Prop) (K A t x : X) := r x K ∧ Reads r A t x

def Acts (r : X → X → Prop) (G K A t x : X) :=
  ∃ h, Image r G t h ∧ Legal r K A h x

theorem legalFormula (r : X → X → Prop) (K A : X) : Formula r (Legal r K A) := by
  intro Γ instScope t x ht hx
  exact .both (.mem hx (.param K)) (TypedPure.reads (.param A) ht hx)

theorem actsFormula (r : X → X → Prop) (G K A : X) : Formula r (Acts r G K A) := by
  intro Γ instScope t x ht hx
  unfold Acts
  apply TypedPure.ex
  exact .both (imagePure G (.wk ht) .top) (legalFormula r K A .top (.wk hx))

theorem Solution.legal (u : Solution r d E (Legal r K A) f) :
    Solution r d K (Reads r A) f := by
  refine ⟨⟨u.1.1,u.1.2.1,?_⟩,?_⟩
  · intro j x e
    obtain ⟨_,_,m,_⟩ := u.2 j x e
    exact m
  intro j x e
  obtain ⟨w,q,_,a⟩ := u.2 j x e
  exact ⟨w,q,a⟩

theorem guardedSolution (S : Sets r) (ord : Ordinal r d) (ser : Serial r d K (Reads r A))
    (sub : ∀ x, r x K → r x E) (u : Solution r d E (Guard r E (Legal r K A)) f) :
    Solution r d K (Reads r A) f := by
  refine (guardSound S ord (legalFormula r K A) ?_ u).legal
  intro j mj w h
  obtain ⟨x,m,e⟩ := ser j mj w h.legal.1
  exact ⟨x,sub x m,m,e⟩

#print axioms Image.history
#print axioms guardedSolution
end LTF.CHOICE.Collapse

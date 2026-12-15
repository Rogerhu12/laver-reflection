import LTF.CHOICE.CollapsePiece

/-! Gluing conditions across a disjoint partition of the key set.
The smallness proof uses internal enumerations of the two pieces. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L A B W p q t : X}

def Glued (r : X → X → Prop) (p q t : X) := ∀ z, r z t ↔ r z p ∨ r z q

theorem Glued.swap (e : Glued r p q t) : Glued r q p t :=
  fun z => (e z).trans or_comm

theorem Glued.read (e : Glued r p q t) {x y : X} (m : Reads r t x y) :
    Reads r p x y ∨ Reads r q x y := by
  obtain ⟨z,mz,o⟩ := m
  exact ((e z).mp mz).imp (fun h => ⟨z,h,o⟩) (fun h => ⟨z,h,o⟩)

theorem Glued.restrict (e : Glued r p q t) (g : Partition r K A B)
    (u : Condition r d A L p) (v : Condition r d B L q) : Piece r A t p := by
  intro z
  constructor
  · intro m
    obtain ⟨x,y,mx,_,o⟩ := u.typed z m
    exact ⟨(e z).mpr (.inl m),x,y,mx,o⟩
  rintro ⟨m,x,y,mx,o⟩
  rcases (e z).mp m with h|h
  · exact h
  exact (g.disjoint x mx (v.key x ⟨y,z,h,o⟩)).elim

theorem Glued.small (e : Glued r p q t) (ord : Ordinal r d)
    (u : Small r d K p) (v : Small r d K q) : Small r d K t := by
  intro f inj
  obtain ⟨a,ma,h⟩ := u f inj
  obtain ⟨b,mb,k⟩ := v f inj
  have both : ∃ z, r z d ∧ ∀ i, r i a ∨ r i b → r i z := by
    rcases ord.2.2 a b ma mb with eq|l|l
    · subst b
      exact ⟨a,ma,fun i w => w.elim id id⟩
    · exact ⟨b,mb,fun i w => w.elim (ord.2.1 b mb a l i) id⟩
    exact ⟨a,ma,fun i w => w.elim id (ord.2.1 a ma b l i)⟩
  obtain ⟨z,mz,le⟩ := both
  refine ⟨z,mz,?_⟩
  rintro i x hit ⟨y,o⟩
  exact le i ((e.read o).imp (fun a => h i x hit ⟨y,a⟩) (fun a => k i x hit ⟨y,a⟩))

theorem Partition.glue (g : Partition r K A B) (S : Sets r)
    (reg : Regular r d) (o : WellOrdered r K W)
    (u : Condition r d A L p) (v : Condition r d B L q) :
    ∃ t, Condition r d K L t ∧ Piece r A t p ∧ Piece r B t q := by
  obtain ⟨t,h⟩ := S.rows.join p q
  have e : Glued r p q t := h
  refine ⟨t,⟨?_,?_,e.small reg.limit.1 (u.enlarge S reg o g.left)
    (v.enlarge S reg o g.right)⟩,e.restrict g u v,e.swap.restrict g.flip v u⟩
  · intro z mz
    rcases (h z).mp mz with m|m
    · obtain ⟨x,y,mx,a,b⟩ := u.typed z m
      exact ⟨x,y,g.left x mx,a,b⟩
    obtain ⟨x,y,mx,a,b⟩ := v.typed z m
    exact ⟨x,y,g.right x mx,a,b⟩
  intro x y z a b
  rcases e.read a with l|l
  · rcases e.read b with k|k
    · exact u.one x y z l k
    exact (g.disjoint x (u.key x ⟨y,l⟩) (v.key x ⟨z,k⟩)).elim
  rcases e.read b with k|k
  · exact (g.disjoint x (u.key x ⟨z,k⟩) (v.key x ⟨y,l⟩)).elim
  exact v.one x y z l k

theorem Partition.rebuild (g : Partition r K A B) (h : Condition r d K L t)
    (l : Piece r A t p) (k : Piece r B t q) : Glued r p q t := by
  intro z
  refine ⟨?_,fun v => v.elim (fun a => ((l z).mp a).1) (fun a => ((k z).mp a).1)⟩
  intro m
  obtain ⟨x,y,mx,_,o⟩ := h.typed z m
  exact ((g.cover x).mp mx).imp (fun a => (l z).mpr ⟨m,x,y,a,o⟩)
    (fun b => (k z).mpr ⟨m,x,y,b,o⟩)

#print axioms Partition.glue
end LTF.CHOICE.Collapse

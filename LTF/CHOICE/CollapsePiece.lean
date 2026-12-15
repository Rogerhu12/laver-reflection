import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseGround

/-! Cutting a condition by an internal set of keys.  All statements
refer to the model's own injection tests. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L A B W p q u v : X}

structure Partition (r : X → X → Prop) (K A B : X) : Prop where
  cover : ∀ x, r x K ↔ r x A ∨ r x B
  disjoint : ∀ x, r x A → r x B → False

theorem Partition.left (g : Partition r K A B) : ∀ x, r x A → r x K :=
  fun x m => (g.cover x).mpr (.inl m)

theorem Partition.right (g : Partition r K A B) : ∀ x, r x B → r x K :=
  fun x m => (g.cover x).mpr (.inr m)

theorem Partition.flip (g : Partition r K A B) : Partition r K B A :=
  ⟨fun x => (g.cover x).trans or_comm,fun x m n => g.disjoint x n m⟩

theorem Sets.complement (S : Sets r) (sub : ∀ x, r x A → r x K) :
    ∃ B, Partition r K A B := by
  obtain ⟨B,h⟩ := S.sep (fun x => ¬ r x A) (.neg (.mem .root (.param A))) K
  refine ⟨B,?_,fun x m n => ((h x).mp n).2 m⟩
  intro x
  refine ⟨?_,fun e => e.elim (sub x) (fun q => ((h x).mp q).1)⟩
  intro m
  by_cases a : r x A
  · exact .inl a
  exact .inr ((h x).mpr ⟨m,a⟩)

def KeyIn (r : X → X → Prop) (A z : X) := ∃ x y, r x A ∧ OP r x y z

def Piece (r : X → X → Prop) (A p q : X) :=
  ∀ z, r z q ↔ r z p ∧ KeyIn r A z

theorem keyPure {Γ : Type} [Scope X Γ] {z : Γ → X} (A : X) (hz : SlotVar id z) :
    TypedPure r id (fun e => KeyIn r A (z e)) := by
  unfold KeyIn
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.param A)) (TypedPure.op (.wk .top) .top (.wk (.wk hz)))

theorem pieceFormula (r : X → X → Prop) (A : X) : Formula r (Piece r A) := by
  intro Γ instScope p q hp hq
  unfold Piece
  apply TypedPure.all
  exact .iff' (.mem .top (.wk hq)) (.both (.mem .top (.wk hp)) (keyPure A .top))

theorem Piece.unique (a : Piece r A p q) (S : Sets r) (b : Piece r A p u) : q = u :=
  S.ext q u (fun z => (a z).trans (b z).symm)

theorem Piece.mono (a : Piece r A p q) (b : Piece r A u v)
    (sub : ∀ z, r z p → r z u) : ∀ z, r z q → r z v := by
  intro z m
  obtain ⟨e,k⟩ := (a z).mp m
  exact (b z).mpr ⟨sub z e,k⟩

theorem Condition.piece (h : Condition r d K L p) (S : Sets r)
    (sub : ∀ x, r x A → r x K) : ∃ q, Condition r d A L q ∧ Piece r A p q := by
  obtain ⟨q,a⟩ := S.sep (KeyIn r A) (keyPure A .root) p
  have lift {x y} (e : Reads r q x y) : Reads r p x y := by
    obtain ⟨z,m,o⟩ := e
    exact ⟨z,((a z).mp m).1,o⟩
  refine ⟨q,⟨?_,fun x y z e f => h.one x y z (lift e) (lift f),?_⟩,a⟩
  · intro z m
    obtain ⟨n,x,y,mx,o⟩ := (a z).mp m
    obtain ⟨i,j,_,e,f⟩ := h.typed z n
    obtain ⟨rfl,rfl⟩ := op_unique o f
    exact ⟨_,_,mx,e,o⟩
  intro f inj
  have big : Injects r f d K :=
    ⟨⟨inj.1.1,inj.1.2.1,fun i x e => sub x (inj.1.2.2 i x e)⟩,inj.2⟩
  obtain ⟨b,m,u⟩ := h.small f big
  refine ⟨b,m,?_⟩
  rintro i x e ⟨y,l⟩
  exact u i x e ⟨y,lift l⟩

theorem Condition.enlarge (h : Condition r d A L p) (S : Sets r) (reg : Regular r d)
    (o : WellOrdered r K W) (sub : ∀ x, r x A → r x K) : Small r d K p := by
  have small : WellOrdered r A W :=
    ⟨fun x y m n => o.compare x y (sub x m) (sub y n),
      fun s q => o.least s (fun x e => sub x (q x e))⟩
  obtain ⟨a,f,ma,m,ran⟩ := h.small.enumerated S reg.limit.1 small h.key
  refine Enumerated.small ?_ S reg
  exact ⟨a,f,ma,⟨m.1,m.2.1,fun i x e => sub x (m.2.2 i x e)⟩,ran⟩

#print axioms Condition.piece
#print axioms Condition.enlarge
end LTF.CHOICE.Collapse

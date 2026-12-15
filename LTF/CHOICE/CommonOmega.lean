import LTF.CHOICE.MeanIteration

/-! Two transitive embeddings into one universe identify all natural
numbers and their arithmetic, even when the ambient universe is much
larger than the rank segment in which a proof is interpreted. -/
namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.G LTF.CHOICE.Arithmetic
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop}

structure Comparison (w : World M X) (v : World M Y) (s : Z → Z → Prop) where
  left : X → Z
  right : Y → Z
  first : G.Initial w.mem s left
  second : G.Initial v.mem s right
  ground : Base w.mem
  target : Base v.mem
  common : Base s
  inf : ∃ a, InductiveSet w.mem a
  inf' : ∃ a, InductiveSet v.mem a
  equalDef : Definable₂ (fun i j => left (w.read i) = right (v.read j))

namespace Comparison
variable (C : Comparison w v s)

def Linked (x : X) (y : Y) := Natural w.mem x ∧ Natural v.mem y ∧ C.left x = C.right y

theorem fromLeft {x : X} (h : Natural w.mem x) : ∃ y, C.Linked x y := by
  obtain ⟨_,u⟩ := C.inf
  obtain ⟨_,t⟩ := C.inf'
  obtain ⟨y,n,e⟩ := pullNatural C.second t (sendNatural C.first C.ground C.common u h)
  exact ⟨y,h,n,e.symm⟩

theorem fromRight {y : Y} (h : Natural v.mem y) : ∃ x, C.Linked x y := by
  obtain ⟨_,u⟩ := C.inf
  obtain ⟨_,t⟩ := C.inf'
  obtain ⟨x,n,e⟩ := pullNatural C.first u (sendNatural C.second C.target C.common t h)
  exact ⟨x,n,h,e⟩

variable {C} {a b : X} {c d : Y}

theorem Linked.eq (h : C.Linked a c) (k : C.Linked b d) : a = b ↔ c = d := by
  constructor
  · intro e
    apply C.second.inject
    rw [← h.2.2,← k.2.2,e]
  intro e
  apply C.first.inject
  rw [h.2.2,k.2.2,e]

theorem Linked.mem (h : C.Linked a c) (k : C.Linked b d) : w.mem a b ↔ v.mem c d := by
  rw [C.first.edge,C.second.edge,h.2.2,k.2.2]

theorem Linked.successor (h : C.Linked a c) :
    ∃ x y, C.Linked x y ∧ Next w.mem a x ∧ Next v.mem c y := by
  obtain ⟨x,u⟩ := nextExists C.ground a
  obtain ⟨y,l⟩ := nextExists C.target c
  have g := sendNext C.first u
  rw [h.2.2] at g
  exact ⟨x,y,⟨succ C.ground h.1 u,succ C.target h.2.1 l,
    C.common.ext _ _ (fun z => (g z).trans (sendNext C.second l z).symm)⟩,u,l⟩

variable (C)

theorem emptyPair : ∃ x y, C.Linked x y ∧ EmptyAt w.mem x ∧ EmptyAt v.mem y := by
  obtain ⟨_,⟨x,_,h⟩,_⟩ := C.inf
  obtain ⟨_,⟨y,_,k⟩,_⟩ := C.inf'
  exact ⟨x,y,⟨zero C.ground h,zero C.target k,C.common.ext _ _
    (fun z => iff_of_false (sendEmpty C.first h z) (sendEmpty C.second k z))⟩,h,k⟩

def Calculates (F : X → X → X → Prop) (G : Y → Y → Y → Prop) :=
  ∀ {a b c d}, C.Linked a c → C.Linked b d →
    ∃ x y, C.Linked x y ∧ (∀ z, F a b z ↔ z = x) ∧ (∀ z, G c d z ↔ z = y)

theorem calculate {F : X → X → X → Prop} {G : Y → Y → Y → Prop}
    {R : Z → Z → Z → Prop}
    (wf : ∀ a, Natural w.mem a → Operation w.mem (F a))
    (vg : ∀ c, Natural v.mem c → Operation v.mem (G c))
    (tr : ∀ u, Natural s u → Operation s (R u))
    (up : ∀ a b x, F a b x → R (C.left a) (C.left b) (C.left x))
    (down : ∀ c d y, G c d y → R (C.right c) (C.right d) (C.right y)) :
    C.Calculates F G := by
  intro a b c d l k
  have f := wf a l.1
  have g := vg c l.2.1
  obtain ⟨x,h,e⟩ := f.total b k.1
  obtain ⟨y,u,t⟩ := g.total d k.2.1
  have j := up _ _ _ e
  rw [l.2.2,k.2.2] at j
  obtain ⟨_,i⟩ := C.inf'
  have send := fun (q : Y) (n : Natural v.mem q) => sendNatural C.second C.target C.common i n
  have eq := (tr _ (send _ l.2.1)).single _ (send _ k.2.1) _ _ j (down _ _ _ t)
  refine ⟨x,y,⟨h,u,eq⟩,fun z => ⟨fun m => f.single _ k.1 _ _ m e,?_⟩,
    fun z => ⟨fun m => g.single _ k.2.1 _ _ m t,?_⟩⟩
  · rintro rfl
    exact e
  rintro rfl
  exact t

theorem plus : C.Calculates (Plus w.mem) (Plus v.mem) := by
  obtain ⟨_,i⟩ := C.inf
  obtain ⟨_,j⟩ := C.inf'
  exact C.calculate (R := Plus s) (fun _ => plusOp C.ground i) (fun _ => plusOp C.target j)
    (fun _ => plusOp C.common (sendInductive C.first i))
    (fun _ _ _ => sendPlus C.first) (fun _ _ _ => sendPlus C.second)

theorem times : C.Calculates (Times w.mem) (Times v.mem) := by
  obtain ⟨_,i⟩ := C.inf
  obtain ⟨_,j⟩ := C.inf'
  exact C.calculate (R := Times s) (fun _ => timesOp C.ground i) (fun _ => timesOp C.target j)
    (fun _ => timesOp C.common (sendInductive C.first i))
    (fun _ _ _ => sendTimes C.first) (fun _ _ _ => sendTimes C.second)

theorem power : C.Calculates (Power w.mem) (Power v.mem) := by
  obtain ⟨_,i⟩ := C.inf
  obtain ⟨_,j⟩ := C.inf'
  exact C.calculate (R := Power s) (fun _ => powerOp C.ground i) (fun _ => powerOp C.target j)
    (fun _ => powerOp C.common (sendInductive C.first i))
    (fun _ _ _ => sendPower C.first) (fun _ _ _ => sendPower C.second)

#print axioms power
end Comparison
end LTF.CHOICE

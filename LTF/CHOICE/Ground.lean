import LTF.CHOICE.Scope
import LTF.CHOICE.Generic
import LTF.DESCENT.Value
import LTF.G.Predicates

/-! Every forcing order given by a pair of ground sets has a generic
filter definable over the arithmetic model. Only the *outside* predicate
of that filter is arithmetic. We never put it in the ground universe. -/
namespace LTF.CHOICE
open LTF.A.Model Lift DESCENT G
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}

structure Poset (r : X → X → Prop) where
  base : X
  graph : X
  refl : ∀ x, r x base → Reads r graph x x
  trans : ∀ {x y z}, r x base → r y base → r z base →
    Reads r graph x y → Reads r graph y z → Reads r graph x z

namespace Poset
variable (P : Poset r)
abbrev Cond := {x : X // r x P.base}

def order : Order P.Cond where
  le p q := Reads r P.graph p.val q.val
  refl p := P.refl _ p.property
  trans := fun {x y z} => P.trans x.property y.property z.property

def Realizes (H : P.Cond → Prop) (K : X → Prop) := ∀ x : P.Cond, H x ↔ K x.val

/-- The dense requirements are exactly the traces of ground sets. -/
structure Ground (H : P.Cond → Prop) : Prop extends Filter P.order H where
  meetSet : ∀ a p, H p → P.order.DenseBelow p (fun x => r x.val a) →
    ∃ x, H x ∧ r x.val a

theorem Ground.meets {P : Poset r} {H : P.Cond → Prop} (g : P.Ground H)
    {Q : X → Prop} (s : Slice r Q) {p : P.Cond} (m : H p)
    (d : P.order.DenseBelow p (fun x => Q x.val)) : ∃ x, H x ∧ Q x.val := by
  obtain ⟨a,h⟩ := s P.base
  obtain ⟨x,k,l⟩ := g.meetSet a p m (by
    intro y u
    obtain ⟨z,b,c⟩ := d y u
    exact ⟨z,b,(h _).mpr ⟨z.property,c⟩⟩)
  exact ⟨x,k,((h _).mp l).2⟩

theorem principal (sep : CutsFor r) (q : P.Cond) :
    ∃ a, ∀ p : P.Cond, r p.val a ↔ P.order.le p q := by
  obtain ⟨a,h⟩ := sep (fun x => Reads r P.graph x q.val)
    (TypedPure.reads (.param _) .root (.param _)) P.base
  exact ⟨a,fun p => (h p.val).trans (and_iff_right p.property)⟩
end Poset

structure Indexed (M X : Type) [Ops M] extends Naming M X where
  mem : X → X → Prop
  memDef : Definable₂ (fun i j => mem (read i) (read j))

namespace Indexed
variable (w : Indexed M X)

theorem allRead (F : X → Prop) : (∀ x, F x) ↔ ∀ i, F (w.read i) :=
  ⟨fun h _ => h _,fun h x => by simpa only [w.read_quote] using h (w.quote x)⟩

theorem exRead (F : X → Prop) : (∃ x, F x) ↔ ∃ i, F (w.read i) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨w.quote x,by rw [w.read_quote]; exact h⟩
  exact fun ⟨_,h⟩ => ⟨_,h⟩

omit [IsPA M] in
private theorem doubleAux {E R : M → M → Prop} (e : Definable₂ E) (r : Definable₂ R) :
    RULES.Definable₃ (fun a b c => ∀ z, R z c ↔ E z a ∨ E z b) := by
  unfold RULES.Definable₃
  definable

theorem doubleDef :
    RULES.Definable₃ (fun a b c => Double w.mem (w.read a) (w.read b) (w.read c)) := by
  simp only [Double, allRead w]
  exact doubleAux w.equality w.memDef

theorem pairDef :
    RULES.Definable₃ (fun a b c => OP w.mem (w.read a) (w.read b) (w.read c)) := by
  simp only [RULES.Definable₃, OP, exRead w]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply RULES.app₃ (doubleDef w) <;> definable
  apply dp_and <;> apply RULES.app₃ (doubleDef w) <;> definable

theorem readsDef (a : X) :
    Definable₂ (fun i j => Reads w.mem a (w.read i) (w.read j)) := by
  have h : Definable₂ (fun i j => Reads w.mem (w.read (w.quote a)) (w.read i) (w.read j)) := by
    simp only [Definable₂, Reads, exRead w]
    apply dp_ex
    apply dp_and
    · apply app₂ w.memDef <;> definable
    apply RULES.app₃ (pairDef w) <;> definable
  rwa [w.read_quote] at h

theorem memberDef (a : X) : Definable (fun i => w.mem (w.read i) a) := by
  have h := app₂ w.memDef (dt_var (0 : Fin 1)) (dt_const (w.quote a))
  rw [w.read_quote] at h
  exact h

variable (P : Poset w.mem) (p : P.Cond)
noncomputable def clip (i : M) : P.Cond := by
  classical
  exact if h : w.mem (w.read i) P.base then ⟨w.read i,h⟩ else p

theorem onto (x : P.Cond) : clip w P p (w.quote x.val) = x := by
  have h : w.mem (w.read (w.quote x.val)) P.base := by rw [w.read_quote]; exact x.property
  unfold clip
  rw [dif_pos h]
  exact Subtype.ext (w.read_quote _)

def Index (i j : M) :=
  (w.mem (w.read i) P.base ∧ j = i) ∨
    (¬ w.mem (w.read i) P.base ∧ j = w.quote p.val)

theorem indexDef : Definable₂ (Index w P p) := by
  unfold Definable₂ Index
  apply dp_or <;> apply dp_and
  · exact app₁ (memberDef w _) (dt_var _)
  · definable
  · exact dp_not (app₁ (memberDef w _) (dt_var _))
  · definable

theorem indexHit (i : M) : ∃ j, Index w P p i j := by
  by_cases h : w.mem (w.read i) P.base
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  exact ⟨_,.inr ⟨h,rfl⟩⟩

theorem indexVal {i j : M} (h : Index w P p i j) : (clip w P p i).val = w.read j := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [clip,dif_pos u]
  · rw [clip,dif_neg u,w.read_quote]

def entries (i : M) (x : P.Cond) := w.mem x.val (w.read i)

theorem orderDef : Definable₂ (fun i j => P.order.le (clip w P p i) (clip w P p j)) := by
  have h (i j : M) : P.order.le (clip w P p i) (clip w P p j) ↔
      ∃ x y, Index w P p i x ∧ Index w P p j y ∧ Reads w.mem P.graph (w.read x) (w.read y) := by
    change Reads _ _ _ _ ↔ _
    constructor
    · intro u
      obtain ⟨x,a⟩ := indexHit w P p i
      obtain ⟨y,b⟩ := indexHit w P p j
      exact ⟨x,y,a,b,by rwa [← indexVal w P p a,← indexVal w P p b]⟩
    rintro ⟨x,y,a,b,c⟩
    rwa [indexVal w P p a,indexVal w P p b]
  simp only [Definable₂,h]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ (indexDef w P p) <;> definable
  apply dp_and
  · apply app₂ (indexDef w P p) <;> definable
  apply app₂ (readsDef w _) <;> definable

theorem rowDef : Definable₂ (fun i j => entries w P i (clip w P p j)) := by
  have h (i j : M) : entries w P i (clip w P p j) ↔
      ∃ x, Index w P p j x ∧ w.mem (w.read x) (w.read i) := by
    unfold entries
    constructor
    · intro u
      obtain ⟨x,a⟩ := indexHit w P p j
      exact ⟨x,a,by rwa [← indexVal w P p a]⟩
    rintro ⟨x,a,b⟩
    rwa [indexVal w P p a]
  simp only [Definable₂,h]
  apply dp_ex
  apply dp_and
  · apply app₂ (indexDef w P p) <;> definable
  apply app₂ w.memDef <;> definable

noncomputable def plan : Schedule P.order (entries w P) where
  read := clip w P p
  onto x := ⟨_,onto w P p x⟩
  orderDef := orderDef w P p
  rowDef := rowDef w P p

theorem through : ∃ H, P.Ground H ∧ H p ∧
    Definable (fun i => H (clip w P p i)) := by
  obtain ⟨H,g,h,d⟩ := (plan w P p).through p
  refine ⟨H,⟨g.toFilter,?_⟩,h,d⟩
  intro a q l m
  have e : entries w P (w.quote a) = fun x => w.mem x.val a := by
    unfold entries
    rw [w.read_quote]
  rw [← e] at m
  have b := g.meetBelow _ _ l m
  rw [e] at b
  exact b

#print axioms through
end Indexed

namespace GroundCode
variable (w : World M X)

def indexed : Indexed M X := ⟨w.toNaming,w.mem,w.memDef⟩

theorem allRead (F : X → Prop) : (∀ x, F x) ↔ ∀ i, F (w.read i) :=
  (indexed w).allRead F

theorem exRead (F : X → Prop) : (∃ x, F x) ↔ ∃ i, F (w.read i) :=
  (indexed w).exRead F

theorem doubleDef :
    RULES.Definable₃ (fun a b c => Double w.mem (w.read a) (w.read b) (w.read c)) :=
  (indexed w).doubleDef

theorem pairDef :
    RULES.Definable₃ (fun a b c => OP w.mem (w.read a) (w.read b) (w.read c)) :=
  (indexed w).pairDef

theorem readsDef (a : X) :
    Definable₂ (fun i j => Reads w.mem a (w.read i) (w.read j)) :=
  (indexed w).readsDef a

theorem memberDef (a : X) : Definable (fun i => w.mem (w.read i) a) :=
  (indexed w).memberDef a

variable (P : Poset w.mem) (p : P.Cond)

noncomputable def clip (i : M) : P.Cond := by
  classical
  exact if h : w.mem (w.read i) P.base then ⟨w.read i,h⟩ else p

theorem through : ∃ H, P.Ground H ∧ H p ∧
    Definable (fun i => H (clip w P p i)) :=
  (indexed w).through P p

end GroundCode
end LTF.CHOICE

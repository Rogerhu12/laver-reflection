import LTF.TOPQUOT.Reading
import LTF.DESCENT.Adjacent

/-! The first quotient identifies exactly the names indistinguishable
by the equality cell of a single trace. The domain consists of classes
of internal PA model elements, and is independent of the formula. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

structure Table (M : Type) [Ops M] where
  V : M → Prop
  E : M → M → Prop
  R : M → M → Prop
  defined : Definable V
  eqDef : Definable₂ E
  equiv : Equivalence E
  congr : ∀ {x y a b}, E x a → E y b → (R x y ↔ R a b)
  eqAt : ∀ i j e x y, Lookup e i x → Lookup e j y →
    (V (pair (equal i j) e) ↔ E x y)
  memAt : ∀ i j e x y, Lookup e i x → Lookup e j y →
    (V (pair (member i j) e) ↔ R x y)
  neg : ∀ q e, V (pair (negCode q) e) ↔ ¬ V (pair q e)
  imp : ∀ q c e, V (pair (arrow q c) e) ↔ (V (pair q e) → V (pair c e))
  all : ∀ i q e, V (pair (each i q) e) ↔ ∀ x f, Assignment.Change e i x f → V (pair q f)

namespace Table
variable (D : Table M)

def eqv : Setoid M := ⟨D.E,D.equiv⟩
def Domain := Quotient D.eqv
def cls (a : M) : D.Domain := Quotient.mk D.eqv a

omit [IsPA M] in
theorem eq_cls {x y : M} : D.cls x = D.cls y ↔ D.E x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

omit [IsPA M] in
theorem rep (x : D.Domain) : ∃ a, D.cls a = x := by
  refine Quotient.inductionOn x ?_
  exact fun a => ⟨a,rfl⟩

def edge (a b : D.Domain) : Prop :=
  Quotient.lift₂ D.R (fun _ _ _ _ left right => propext (D.congr left right)) a b

omit [IsPA M] in
theorem edge_cls (x y : M) : D.edge (D.cls x) (D.cls y) ↔ D.R x y :=
  Iff.rfl

omit [IsPA M] in
theorem clsDef : Definable₂ (fun x y => D.cls x = D.cls y) := by
  simp only [D.eq_cls]
  exact D.eqDef

noncomputable def names : Naming M D.Domain where
  read := D.cls
  quote x := Classical.choose (D.rep x)
  read_quote x := Classical.choose_spec (D.rep x)
  equality := D.clsDef

noncomputable def reading : Reading M D.Domain where
  names := D.names
  mem := D.edge
  eval q e := D.V (pair q e)
  defined := app₁ D.defined (dt_pair (dt_var 0) (dt_var 1))
  eqAt i j e := by
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    rw [D.names.ofLookup left,D.names.ofLookup right]
    exact (D.eqAt i j e x y left right).trans D.eq_cls.symm
  memAt i j e := by
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    rw [D.names.ofLookup left,D.names.ofLookup right]
    exact (D.memAt i j e x y left right).trans (D.edge_cls x y).symm
  negAt := D.neg
  impAt := D.imp
  inst i q e h x := (D.all i q e).mp h _ _ (D.names.writes e i x)
  gen i q e h := (D.all i q e).mpr (fun _ _ k => h _ (Off.ofChange D.names k))

noncomputable def raw : World M D.Domain := D.reading.world

theorem transfer {q : M} (good : WF q) (e : M) :
    D.raw.holds q e ↔ D.V (pair q e) :=
  D.reading.atWF good e

theorem holdsAt (a : B.Fm) (e : M) :
    D.V (pair (num a.code) e) ↔ B.Fm.Holds D.edge (D.raw.env e) a :=
  (D.transfer (wfNumeral a) e).symm.trans (D.raw.standard a e)

theorem valueAt {e i x : M} (h : Lookup e i x) :
    D.raw.value e i = D.cls x :=
  D.raw.ofLookup h

theorem atAssignment {q e f : M} (good : WF q)
    (same : ∀ i x y, Lookup e i x → Lookup f i y → D.E x y) :
    D.V (pair q e) ↔ D.V (pair q f) := by
  apply D.reading.respects good e f
  intro i
  obtain ⟨x,l⟩ := Diagonal.existsLookup e i
  obtain ⟨y,r⟩ := Diagonal.existsLookup f i
  change D.raw.value e i = D.raw.value f i
  rw [D.valueAt l,D.valueAt r]
  exact D.eq_cls.mpr (same i x y l r)

#print axioms raw
#print axioms holdsAt
#print axioms atAssignment
end Table
end LTF.TOPQUOT

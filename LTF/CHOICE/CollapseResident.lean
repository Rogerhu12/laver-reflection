import LTF.CHOICE.CollapseSubsets

/-! A low set belongs to a prefix exactly when it has a bounded
name evaluated by that prefix's filter.  The predicate in the
terminal universe will quantify only over internal objects. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {d a b : X} {δ a' : Y} {B : Base s} {R : Y → Prop}

def Resident (B : Base s) (δ : Y) (R : Y → Prop) (i : X → Y) :=
  ∀ z, s z (B.stage δ) → (R z ↔ ∃ x, i x = z)

def SizeBelow (s : Y → Y → Prop) (A δ : Y) :=
  ∃ u f, s u δ ∧ Injects s f A u

def Stable (B : Base s) (R : Y → Prop) (k : Y) :=
  ∀ z, Sub s z (B.stage k) → R z

theorem subStage (B : Base s) (m : s a' δ) {z : Y}
    (k : Sub s z (B.stage a')) : s z (B.stage δ) :=
  (B.stageFormula _ _).mpr ⟨_,m,k⟩

theorem Resident.stage (h : Resident B δ R i) (I : Initial r s i)
    (A : Base r) (ord : Ordinal r a) (m : s (i a) δ)
    (all : ∀ z, s z (B.stage (i a)) → R z) : i (A.stage a) = B.stage (i a) := by
  apply stageStable I A B ord
  intro z mz
  have low : s z (B.stage δ) :=
    (B.stageFormula _ _).mpr ⟨i a,m,(B.stageClosed (initialOrdinal I _ ord)) z mz⟩
  exact (h z low).mp (all z mz)

theorem Resident.subsets (h : Resident B δ R i) (I : Initial r s i)
    (A : Base r) (short : Recovers r s i d)
    {k : Y} (mk : s k δ) {U f : X} (eq : i U = B.stage k)
    (mb : r b d) (md : s (i d) δ) (ord : Ordinal s δ) (inj : Injects r f U b) :
    Stable B R k ∧ SizeBelow s (B.stage k) δ := by
  constructor
  · intro z sub
    apply (h z (subStage B mk sub)).mpr
    rw [← eq] at sub
    exact short.subset I A.toSets B.toSets mb inj sub
  rw [← eq]
  exact ⟨i b,i f,ord.1 _ md _ ((I.edge _ _).mp mb),injectUp I inj⟩

theorem terminalRegular (I : Initial r s i)
    (short : Recovers r s i d) (ma : r a d) (ab : r a b) (reg : Regular r b) :
    RegularOn s (i a) (i b) := by
  intro f m
  obtain ⟨g,k,rfl⟩ := short a ma b f m
  obtain ⟨c,mc,h⟩ := reg.bound a ab g k
  refine ⟨_,(I.edge _ _).mp mc,?_⟩
  intro u v e
  obtain ⟨p,q,_,rfl,t⟩ := oldEntry I e
  exact (I.edge _ _).mp (h p q t)

#print axioms Resident.subsets
end LTF.CHOICE.Collapse

import LTF.DESCENT.RepairOps

/-! A reading on names can have many codes for one element. Its
universal elimination uses a chosen representative. For introduction
we allow every reassignment preserving the other semantic values.
Induction inside the PA model proves invariance for *all* well-formed
formula codes before the reading is turned into a World. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

def Agrees (n : Naming M X) (e f : M) : Prop :=
  ∀ j, n.value e j = n.value f j

def Off (n : Naming M X) (i e f : M) : Prop :=
  ∀ j, j ≠ i → n.value f j = n.value e j

theorem Off.ofChange {e f x i : M} (n : Naming M X) (h : Assignment.Change e i x f) :
    Off n i e f := by
  intro j ne
  obtain ⟨u,hu⟩ := Diagonal.existsLookup e j
  exact (n.ofLookup (h.2 j ne u hu)).trans (n.ofLookup hu).symm

theorem Off.compare {n : Naming M X} {i e f : M} (h : Off n i e f) :
    Agrees n (n.put e i (n.value f i)) f := by
  intro j
  by_cases eq : j = i
  · subst j
    exact n.here ..
  rw [n.other _ _ eq,h j eq]

theorem Agrees.put {n : Naming M X} {e f : M} (a : Agrees n e f) (i : M) (x : X) :
    Agrees n (n.put e i x) (n.put f i x) := by
  intro j
  by_cases eq : j = i
  · subst j
    rw [n.here,n.here]
  rw [n.other _ _ eq,n.other _ _ eq,a j]

structure Reading (M X : Type) [Ops M] [IsPA M] where
  names : Naming M X
  mem : X → X → Prop
  eval : M → M → Prop
  defined : Definable₂ eval
  eqAt : ∀ i j e, eval (equal i j) e ↔ names.value e i = names.value e j
  memAt : ∀ i j e, eval (member i j) e ↔ mem (names.value e i) (names.value e j)
  negAt : ∀ a e, eval (negCode a) e ↔ ¬ eval a e
  impAt : ∀ a b e, eval (arrow a b) e ↔ (eval a e → eval b e)
  inst : ∀ i a e, eval (each i a) e → ∀ x, eval a (names.put e i x)
  gen : ∀ i a e, (∀ f, Off names i e f → eval a f) → eval (each i a) e

namespace Reading
variable (D : Reading M X) {q i e f : M}

def Respects (q : M) :=
  ∀ e f, Agrees D.names e f → (D.eval q e ↔ D.eval q f)

theorem respectsDef : Definable D.Respects := by
  unfold Definable Respects
  apply dp_all
  apply dp_all
  apply dp_imp
  · unfold Agrees
    apply dp_all
    apply D.names.dpSame <;> apply dt_var
  apply dp_iff <;> apply app₂ D.defined <;> apply dt_var

theorem universal (resp : D.Respects q) (i e : M) :
    D.eval (each i q) e ↔ ∀ x, D.eval q (D.names.put e i x) := by
  refine ⟨D.inst _ _ _,fun h => D.gen _ _ _ ?_⟩
  intro f move
  exact (resp _ _ move.compare).mp (h _)

theorem respects (w : WF q) : D.Respects q := by
  apply onFormula D.Respects D.respectsDef _ _ _ _ _ w
  · intro i j e f h
    rw [D.eqAt,D.eqAt,h i,h j]
  · intro i j e f h
    rw [D.memAt,D.memAt,h i,h j]
  · intro a _ h e f eq
    rw [D.negAt,D.negAt,h e f eq]
  · intro a b _ _ ha hb e f eq
    rw [D.impAt,D.impAt,ha e f eq,hb e f eq]
  intro i a _ ha e f eq
  rw [D.universal ha,D.universal ha]
  exact forall_congr' fun x => ha _ _ (eq.put i x)

theorem holdsDef : Definable₂ (fun q e => D.eval (Repair.code q) e) := by
  have showAt (q e : M) : D.eval (Repair.code q) e ↔
      ∃ u, Repair.code q = u ∧ D.eval u e :=
    ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  simp only [showAt]
  unfold Definable₂
  apply dp_ex
  apply dp_and
  · apply app₂ Repair.defined <;> apply dt_var
  apply app₂ D.defined <;> apply dt_var

noncomputable def world : World M X where
  toNaming := D.names
  mem := D.mem
  holds q e := D.eval (Repair.code q) e
  defined := D.holdsDef
  eqAt i j e := by rw [Repair.eqOp,D.eqAt]
  memAt i j e := by rw [Repair.memOp,D.memAt]
  negAt a e := by rw [Repair.negOp,D.negAt]
  impAt a b e := by rw [Repair.impOp,D.impAt]
  allAt i a e := by
    rw [Repair.allOp]
    exact D.universal (D.respects (Repair.formed a)) _ _

theorem atWF (w : WF q) (e : M) : D.world.holds q e ↔ D.eval q e := by
  change D.eval (Repair.code q) e ↔ _
  rw [Repair.sameCode w]

theorem congr (q : M) (h : Agrees D.names e f) :
    D.world.holds q e ↔ D.world.holds q f :=
  D.respects (Repair.formed q) _ _ h

#print axioms respects
#print axioms world
#print axioms atWF
end Reading
end LTF.TOPQUOT

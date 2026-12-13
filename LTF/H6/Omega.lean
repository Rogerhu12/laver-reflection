import LTF.H6.History
import LTF.H6.Semantics

/-!
# Internal natural numbers at every height

The ordinal (1,0) realizes the set of all internal finite ordinals.
To show leastness we apply induction with a parameter for an arbitrary
inductive object. This works even for a nonstandard PA index.
-/
namespace LTF.H6.Omega
open Laver.Arith
open LTF.A.Model
open LTF.H6.Names (ord finite_dom)
open LTF.B.Fm (setAt)
open LTF.B.ArithGraph (InOmega)

variable {M : Type} [Ops M] [IsPA M] {h i k : M}

def numeral (h k : M) : Obj h := ⟨ord (num 0) k,finite_dom k h⟩

def omegaObj (h : M) : Obj h :=
  ⟨ord (num 1) (num 0),Names.ord_dom (by
    rw [A.Model.numeral 0]
    exact succ_lt_succ (zero_lt_succ _))⟩

theorem zero (h : M) (x : Obj h) : ¬ rel x (numeral h (num 0)) :=
  History.empty x.val

theorem step (h k : M) : B.IsSucc rel (numeral h k) (numeral h (S k)) := by
  intro z
  have eq : z.val = History.beta k ↔ z = numeral h k :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  exact (History.successor k z.val).trans (or_congr Iff.rfl eq)

theorem omegaRow (x : Obj h) :
    rel x (omegaObj h) ↔ ∃ k, x.val = ord (num 0) k := by
  change Names.mem x.val (ord (num 1) (num 0)) ↔ _
  rw [Names.mem_ord]
  constructor
  · rintro ⟨j,l,e,d⟩
    rcases d with d|⟨_,d⟩
    · rw [A.Model.numeral 0] at d
      have ej : j = num 0 := (lt_succ.mp d).resolve_left (not_lt_zero j)
      exact ⟨l,ej ▸ e⟩
    · exact (not_lt_zero l d).elim
  · rintro ⟨l,e⟩
    exact ⟨num 0,l,e,.inl zero_lt_one⟩

/-- Definability of the membership test at the parameter s. Each
of the three possible constructors contributes its own arithmetic
predicate, including the constant-true branch at a boundary. -/
theorem memDef (s : Obj h) : Definable (fun k => rel (numeral h k) s) := by
  change Definable (fun k => Names.mem (ord (num 0) k) s.val)
  rcases Names.inspect s.property with ⟨u,v,e,_⟩|⟨u,e,_⟩|⟨t,e,_⟩
  · simp only [e,Names.comparable,Names.before]
    definable
  · have eq : (fun k => Names.mem (ord (num 0) k) s.val) =
        (fun _ : M => (num 0 : M) = num 0) := by
      funext k
      rw [e,Names.mem_bound]
      exact propext (iff_of_true (finite_dom k u) rfl)
    rw [eq]
    definable
  · simp only [e,Names.mem_bag]
    unfold bit ord pair S
    definable

/-- Expand the actual three names used in X.natFm. -/
theorem test (x : Obj h) :
    InOmega rel x ↔ ∀ s : Obj h,
      (∀ z, (∀ u, ¬ rel u z) → rel z s) →
      (∀ z, rel z s → ∀ v, B.IsSucc rel z v → rel v s) →
      rel x s := by
  let f := fun (s z : Obj h) => setAt (setAt (fun _ => x) 3 s) 4 z
  change (∀ s : Obj h,
    (∀ z : Obj h, B.Fm.Holds rel (f s z) (B.emptyAt 4) → rel z s) →
    (∀ z : Obj h, rel z s → ∀ v : Obj h,
      B.Fm.Holds rel (setAt (f s z) 5 v) (B.succAt 4 5) → rel v s) →
    rel x s) ↔ _
  simp only [B.holds_emptyAt,B.holds_succAt]
  <;> rfl

theorem contains (s : Obj h)
    (base : ∀ z, (∀ u, ¬ rel u z) → rel z s)
    (next : ∀ z, rel z s → ∀ v, B.IsSucc rel z v → rel v s) (k : M) :
    rel (numeral h k) s :=
  induction_on k (memDef s) (base _ (zero h))
    (fun j ih => next _ ih _ (step h j))

theorem omegaBase (z : Obj h) (hz : ∀ u, ¬ rel u z) : rel z (omegaObj h) := by
  have ez : z = numeral h (num 0) :=
    Semantics.extensional (fun u => iff_of_false (hz u) (zero h u))
  exact (omegaRow z).mpr ⟨num 0,congrArg Subtype.val ez⟩

theorem omegaStep (z : Obj h) (hz : rel z (omegaObj h)) (v : Obj h)
    (hv : B.IsSucc rel z v) : rel v (omegaObj h) := by
  obtain ⟨k,e⟩ := (omegaRow z).mp hz
  have ez : z = numeral h k := Subtype.ext e
  rw [ez] at hv
  have ev : v = numeral h (S k) :=
    Semantics.extensional fun u => (hv u).trans ((step h k u).symm)
  exact (omegaRow v).mpr ⟨S k,congrArg Subtype.val ev⟩

theorem inOmega (x : Obj h) :
    B.ArithGraph.InOmega rel x ↔ ∃ k, x.val = Names.ord (num 0) k := by
  rw [test]
  constructor
  · intro all
    exact (omegaRow x).mp (all (omegaObj h) omegaBase omegaStep)
  · rintro ⟨k,e⟩ s base next
    have ex : x = numeral h k := Subtype.ext e
    rw [ex]
    exact contains s base next k

theorem identifies (x : Obj h) : rel x (omegaObj h) ↔ InOmega rel x :=
  (omegaRow x).trans (inOmega x).symm

/-- T05 with all transported names available. -/
theorem natural (θ : Nat → Obj h) (e : (θ 0).val = Names.ord (num 0) k) :
    B.Fm.Holds rel θ (B.ArithGraph.natural 0 (m := 6)).body :=
  (B.ArithGraph.holds_natural _).mpr ((inOmega (θ 0)).mpr ⟨k,e⟩)

/-- T08 with a witness in the same domain and a full biconditional
for every variable assignment, including nonstandard numerals. -/
theorem above (θ : Nat → Obj h) (e : (θ 1).val = Names.ord i (num 0))
    (hi : lt (num 1) i) :
    B.Fm.Holds rel θ (B.EmbeddingFormula.aboveOmega 1 (m := 6)).body := by
  let w := B.ArithGraph.fresh 6
  let t := B.ArithGraph.fresh 7
  change B.Fm.Holds rel θ (B.ArithGraph.existsF
    (B.ArithGraph.conj (B.ArithGraph.mem w (B.ArithGraph.u (1 : Fin 6)))
      (B.ArithGraph.univ (B.ArithGraph.equivF
        (B.ArithGraph.mem t (B.ArithGraph.u w)) (B.ArithGraph.natural t))))).body
  rw [B.ArithGraph.holds_ex]
  refine ⟨omegaObj h,?_⟩
  rw [B.ArithGraph.holds_conj,B.ArithGraph.holds_mem,B.ArithGraph.holds_univ]
  constructor
  · change Names.mem (ord (num 1) (num 0)) (θ 1).val
    rw [e,Names.comparable]
    exact .inl hi
  · intro x
    rw [B.ArithGraph.holds_equiv,B.ArithGraph.holds_mem,B.ArithGraph.holds_natural]
    exact identifies x

theorem natAt (σ : Fin 14 → M) (θ : Nat → Obj h)
    (height : S (val (L1.Rows.env 6 σ) stage) = h)
    (agree : ∀ i, σ (Semantics.index 6 i) = (θ i).val)
    (e : σ 5 = Names.ord (num 0) (σ 6)) : sat σ (L1.Top.natK a) :=
  (Semantics.part stage (B.ArithGraph.natural 0 (m := 6)) σ θ height agree).mpr
    (natural θ ((agree 0).symm.trans e))

theorem beyond (σ : Fin 14 → M) (θ : Nat → Obj h)
    (height : S (val (L1.Rows.env 6 σ) stage) = h)
    (agree : ∀ j, σ (Semantics.index 6 j) = (θ j).val)
    (e : σ 4 = Names.ord i (num 0)) (hi : lt (num 1) i) : sat σ (L1.Top.beyond a) :=
  (Semantics.part stage (B.EmbeddingFormula.aboveOmega 1 (m := 6)) σ θ height agree).mpr
    (above θ ((agree 1).symm.trans e) hi)

#print axioms inOmega
#print axioms natAt
#print axioms beyond
end LTF.H6.Omega

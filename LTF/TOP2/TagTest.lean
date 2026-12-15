import LTF.TOP2.LabelMatrices
import LTF.TOP2.InterfaceTen
import LTF.B.Codec

/-!
# A single arithmetic test for the ten raw subrow requests

The edge and the cut are fixed arithmetic formulas at the original
eight slots. The test uses the existing operation on payloads with
the same order of parameters. Equality is literal on the cut, and
quantifiers in each of the ten matrices range over that cut.

The first argument of the test names a branch and a parameter block.
An arbitrary internal element of the model can occur in that block.
No evaluation procedure on an arbitrary formula code is used.
-/
namespace LTF.TOP2.TagTest
open Laver.Arith LTF.A.Model
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.TOP3 (Reading)
open LTF.TOP2.LabelMatrices (bodyAt inputs operationAt place pos)
open LTF.TOP2.Interface (rawTenMatrices RawTenSeparation)
open LTF.F.Signs (push)

variable {M : Type} [Ops M] {U : Form 9} {E : Form 10}
  {ρ : Fin 8 → M} {P : M → Prop} {r : M → M → Prop}

abbrev Tag (P : M → Prop) := {x // P x}

def rel (P : M → Prop) (r : M → M → Prop) (x y : Tag P) := r x.val y.val

def levels (U : Form 9) (E : Form 10) : I.Levels where
  lower := U
  upper := U
  copy := E
  edge := E
  sim := .eq (.var 0) (.var 1)

structure Fits (U : Form 9) (E : Form 10) (ρ : Fin 8 → M)
    (P : M → Prop) (r : M → M → Prop) : Prop where
  guard : ∀ x, sat (ext x ρ) U ↔ P x
  edge : ∀ x y, sat (ext x (ext y ρ)) E ↔ r x y

def Fits.reading (f : Fits U E ρ P r) : Reading (levels U E) ρ (rel P r) where
  link x X := x = X.val
  typed x := by
    refine (f.guard x).trans ⟨fun h => ⟨⟨x,h⟩,rfl⟩,?_⟩
    rintro ⟨X,rfl⟩
    exact X.property
  onto X := ⟨X.val,rfl⟩
  same := by
    rintro x y X Y rfl rfl
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  mem := by
    rintro x y X Y rfl rfl
    constructor
    · rintro ⟨z,e,rfl⟩
      exact (f.edge _ _).mp e
    · exact fun e => ⟨X.val,(f.edge _ _).mpr e,rfl⟩

/-- The distinguished placeholder and the raw bound are followed by
the original parameter slots, including slot zero before rebinding. -/
def tail (p : B.Fm) (θ : Nat → Tag P) (b : Tag P) : Fin (span p+3) → M :=
  push (num 0) (push b.val (fun j : Fin (span p+1) => (θ j.val).val))

def address (p : B.Fm) (v : Fin (span p+3) → M) : M :=
  pair (num (span p+3)) (pair (num p.code) (SourcePA.block v))

def name (p : B.Fm) (θ : Nat → Tag P) (b : Tag P) := address p (tail p θ b)

def program (U : Form 9) (E : Form 10) : Form 11 :=
  operationAt (levels U E) B.Fm.code rawTenMatrices

def test (U : Form 9) (E : Form 10) (ρ : Fin 8 → M) (q x : M) :=
  sat (inputs ρ q (num 0) x) (program U E)

/-- The binary predicate has exactly the parameter dependence allowed
for a raw family's test symbol. -/
private theorem binary (ρ : Fin 8 → M) (g : Form 11) :
    Definable₂ (fun q x => sat (inputs ρ q (num 0) x) g) := by
  refine ⟨List.ofFn ρ,?_⟩
  intro k η cover
  have hit (i : Fin 8) : ∃ j, η j = ρ i :=
    cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let σ : Laver.Arith.Sub 11 (k+2) :=
    Fin.cases (.var (slot (k := k) (1 : Fin 2))) (Fin.cases (.num 0)
      (Fin.cases (.var (slot (k := k) (0 : Fin 2)))
        (fun i => .var (param 2 (Classical.choose (hit i))))))
  refine ⟨g.sub σ,?_⟩
  intro e
  rw [sat_sub]
  have he : (fun i => val (join η e) (σ i)) = inputs ρ (e 0) (num 0) (e 1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact join_slot η e 1
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    refine Fin.cases ?_ (fun t => ?_) l
    · exact join_slot η e 0
    · exact (join_param η e (Classical.choose (hit t))).trans (Classical.choose_spec (hit t))
  rw [he]

theorem defined (U : Form 9) (E : Form 10) (ρ : Fin 8 → M) :
    Definable₂ (test U E ρ) := binary ρ (program U E)

/-- The original row clause at a cut. The parameter q and parent a
are both arbitrary model elements, with only a required on the cut. -/
def Rows (P : M → Prop) (r T : M → M → Prop) :=
  ∀ q a, P a → ∃ b, P b ∧ ∀ x, r x b ↔ r x a ∧ T q x

/-- The ten required row instances. For a requested parameter block,
it suffices to realize the test on the indicated parent and to
read the result on the cut. -/
def Requests (U : Form 9) (E : Form 10) (ρ : Fin 8 → M)
    (P : M → Prop) (r : M → M → Prop) :=
  ∀ p ∈ rawTenMatrices, ∀ (θ : Nat → Tag P) (a : Tag P),
    ∃ b, P b ∧ ∀ x : Tag P, r x.val b ↔ r x.val a.val ∧ test U E ρ (name p θ a) x.val

/-- A larger family of tests can reserve these particular addresses.
Other values of that family play no role in this construction. -/
theorem requestsOfRows {T : M → M → Prop} (rows : Rows P r T)
    (reads : ∀ p ∈ rawTenMatrices, ∀ (θ : Nat → Tag P) (a x : Tag P), r x.val a.val →
      (T (name p θ a) x.val ↔ test U E ρ (name p θ a) x.val)) :
    Requests U E ρ P r := by
  intro p hp θ a
  obtain ⟨b,hb,row⟩ := rows (name p θ a) a.val a.property
  refine ⟨b,hb,fun x => (row x.val).trans ?_⟩
  exact ⟨fun e => ⟨e.1,(reads p hp θ a x e.1).mp e.2⟩,
    fun e => ⟨e.1,(reads p hp θ a x e.1).mpr e.2⟩⟩

theorem requests (rows : Rows P r (test U E ρ)) : Requests U E ρ P r :=
  requestsOfRows rows (fun _ _ _ _ _ _ => Iff.rfl)

variable [IsPA M]

/-- At a named query the arity and all old parameters are recovered.
The tag is the external matrix's own code, so different matrices
cannot be confused even if the two arities agree. -/
private theorem readAtAddress (a : I.Levels) (ρ : Fin 8 → M) (ps : List B.Fm)
    (p : B.Fm) (hp : p ∈ ps) (v : Fin (span p+3) → M) (x : M) :
    sat (inputs ρ (address p v) (num 0) x) (operationAt a B.Fm.code ps) ↔
      sat (ext x (join ρ v)) (bodyAt a p) := by
  rw [LabelMatrices.sat_operationAt]
  constructor
  · rintro ⟨q,_,w,e,h⟩
    have pairEq := pair_inj (pair_inj e).2
    have pq : p = q := B.Fm.code_inj.mp (num_inj.mp pairEq.1)
    subst q
    have vw : v = w := SourcePA.block_inj pairEq.2
    subst w
    exact h
  · exact fun h => ⟨p,hp,v,rfl,h⟩

omit [IsPA M] in
private theorem readBody (f : Fits U E ρ P r) (p : B.Fm) (θ : Nat → Tag P) (b x : Tag P) :
    sat (ext x.val (join ρ (tail p θ b))) (bodyAt (levels U E) p) ↔
      r x.val b.val ∧ Holds (rel P r) (setAt θ 0 x) p := by
  let d := span p
  let v := tail p θ b
  let σ := ext x.val (join ρ v)
  let η := fun j => θ (Quotient.Compile.slot d j).val
  have base : L1.Rows.env ((d+3)+1) σ = ρ := funext (join_param ρ v)
  have names (j : Nat) : σ (place d j) = (setAt η 0 x j).val := by
    by_cases e : j = 0
    · simp only [place,setAt,ite_eq_left e] <;> rfl
    · simp only [place,setAt,ite_eq_right e]
      exact join_slot ρ v (pos d j)
  have linked (j : Nat) : f.reading.link (σ (place d j)) (setAt η 0 x j) := names j
  rw [bodyAt,sat_and,L1.Rows.atRel ((d+3)+1),base]
  apply and_congr
  · change sat (ext x.val (ext (join ρ v (slot (k := 8) (1 : Fin (d+3)))) ρ)) E ↔ _
    rw [join_slot]
    exact f.edge _ _
  · refine (f.reading.interpret (j := (d+3)+1) p σ (place d) (setAt η 0 x) base linked).trans
      (B.Fm.holds_congr p ?_)
    intro j hj
    have small : j < span p := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [B.ZFHelpers.above ge] at hj
      contradiction
    by_cases e : j = 0
    · simp only [setAt,ite_eq_left e]
    · simp only [setAt,ite_eq_right e]
      exact congrArg θ (Quotient.Compile.atSlot (Nat.le_of_lt small))

theorem atName (f : Fits U E ρ P r) (p : B.Fm) (hp : p ∈ rawTenMatrices)
    (θ : Nat → Tag P) (b x : Tag P) :
    test U E ρ (name p θ b) x.val ↔
      r x.val b.val ∧ Holds (rel P r) (setAt θ 0 x) p :=
  (readAtAddress (levels U E) ρ rawTenMatrices p hp (tail p θ b) x.val).trans (readBody f p θ b x)

theorem ten (f : Fits U E ρ P r) (ready : Requests U E ρ P r) :
    RawTenSeparation (rel P r) := by
  intro p hp
  apply Quotient.rawValidOfSlices p
  intro θ a
  obtain ⟨b,hb,row⟩ := ready p hp θ a
  refine ⟨⟨b,hb⟩,fun x => ?_⟩
  change r x.val b ↔ r x.val a.val ∧ Holds (rel P r) (setAt θ 0 x) p
  rw [row x,atName f p hp θ a x]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

#print axioms defined
#print axioms requestsOfRows
#print axioms requests
#print axioms atName
#print axioms ten
end LTF.TOP2.TagTest

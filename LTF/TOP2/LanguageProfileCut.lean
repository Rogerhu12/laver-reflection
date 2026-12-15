import LTF.TOP2.TagLevelRows

/-!
# Separation on unbounded arithmetic levels

A fixed formula and assignment need only be checked on pairs of
arbitrarily large labels in one level. Equality probes settle every
case with a small label. Conversely an actual separating row on that
level has a finite profile by the column support theorem.

The predicates in this criterion are evaluated on the final guarded
edge with the composite reader. Only the probes use the primitive
reader. The criterion does not assert locality of the ten matrices.
-/
namespace LTF.TOP2.ProfileCut
open Laver.Arith LTF.A.Model
open LTF.B.Fm (Holds setAt)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (data path)
open LTF.D.Internal.Supply (trial5)
open LTF.TOP2.TagLevel (reader Point Level relation)
open LTF.TOP2.Interface (rawTenMatrices RawTenSeparation)

variable (f P : Form 10) {M : Type} [Ops M] (ρ : Fin 8 → M)

/-- The upper bound on probes is internal. Labels below that same
bound are deliberately absent from the test. -/
def Tail (q : B.Fm) (θ : Nat → Point f ρ) (k d : M) :=
  ∀ x y : Point f ρ, Level (TagCut.prior f reader ρ) k x.val →
    Level (TagCut.prior f reader ρ) k y.val →
    ¬ lt x.val d → ¬ lt y.val d →
    LabelProfiles.Same (Probes.probe f reader P) ρ d x.val y.val →
    (Holds (relation f P ρ) (setAt θ 0 x) q ↔ Holds (relation f P ρ) (setAt θ 0 y) q)

private def composite := Intersections.combine f reader (Probes.test f reader P)
private def formula := (Guard.guarded f (composite f P)).edge

private theorem fits :
    TagTest.Fits (data f reader).old (formula f P) ρ (TagCut.prior f reader ρ)
      (GuardCut.edge f (composite f P) ρ) :=
  ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩

variable [IsPA M]

theorem onLevel {q : B.Fm} {θ : Nat → Point f ρ} {k d : M}
    (h : Tail f P ρ q θ k d) (x y : Point f ρ)
    (hx : Level (TagCut.prior f reader ρ) k x.val)
    (hy : Level (TagCut.prior f reader ρ) k y.val)
    (same : LabelProfiles.Same (Probes.probe f reader P) ρ (Probes.bound d) x.val y.val) :
    Holds (relation f P ρ) (setAt θ 0 x) q ↔ Holds (relation f P ρ) (setAt θ 0 y) q := by
  by_cases small : lt x.val d
  · have eq : x = y := Subtype.ext (Probes.unique f reader P ρ d x.val y.val small same)
    rw [eq]
  by_cases other : lt y.val d
  · have eq : y = x := Subtype.ext (Probes.unique f reader P ρ d y.val x.val other
      (fun i hi => (same i hi).symm))
    rw [eq]
  exact h x y hx hy small other (fun i hi => same i (lt_trans hi (snd_lt_pair (num 5) d)))

variable (tr : sat ρ trial5.lift.lift.lift) (p : M)
    (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include tr hp pos in
theorem ofSeparation (q : B.Fm) (valid : B.Valid (relation f P ρ) (B.ZAx.sep q).form)
    (θ : Nat → Point f ρ) (k : M) : ∃ d, Tail f P ρ q θ k d := by
  obtain ⟨a,layer⟩ := TagLevel.layer f P ρ p hp pos k
  obtain ⟨b,row⟩ := separate (p := q) valid θ a
  obtain ⟨d,obs⟩ := Probes.support f reader P ρ tr b.val b.property
  refine ⟨d,fun x y hx hy _ _ same => ?_⟩
  have eq : relation f P ρ x b ↔ relation f P ρ y b := obs x.val y.val same
  exact ⟨fun e => ((row y).mp (eq.mp ((row x).mpr ⟨(layer x).mpr hx,e⟩))).2,
    fun e => ((row x).mp (eq.mpr ((row y).mpr ⟨(layer y).mpr hy,e⟩))).2⟩

include tr hp pos in
/-- Select the mask and its output after seeing the bound a but
before receiving the element x. Only the level indexed by a is used. -/
theorem slice (q : B.Fm) (hq : q ∈ rawTenMatrices)
    (θ : Nat → Point f ρ) (a : Point f ρ)
    (locality : ∃ d, Tail f P ρ q θ a.val d) :
    G.Row (relation f P ρ)
      (fun x => relation f P ρ x a ∧ Holds (relation f P ρ) (setAt θ 0 x) q) := by
  let U := (data f reader).old
  let E := formula f P
  let T := Probes.test f reader P
  let r := GuardCut.edge f (composite f P) ρ
  let A := fun x => TagCut.prior f reader ρ x ∧ r x a.val
  let addr := TagTest.name q θ a
  let F := TagTest.test U E ρ addr
  have dA : Definable A := by
    have old : Definable (TagCut.prior f reader ρ) :=
      I.Translate.PAInd.definableAt ρ U
    have edge : Definable₂ r := LabelProfiles.binary E ρ
    exact dp_and old (app₂ edge (dt_var (n := 1) 0) (dt_const a.val))
  have dF : Definable F :=
    I.Translate.PAInd.definableAt (ext (num 0) (ext addr ρ)) (TagTest.program U E)
  have meaning (x : Point f ρ) :
      F x.val ↔ relation f P ρ x a ∧ Holds (relation f P ρ) (setAt θ 0 x) q :=
    TagTest.atName (fits f P ρ) q hq θ a x
  obtain ⟨d,tail⟩ := locality
  have descend (x : M) (e : r x a.val) : Level (TagCut.prior f reader ρ) a.val x :=
    TagLevel.down f T ρ tr (x := x) a.property (TagLevel.atSelf _ a.val) e
  have move (x y : M) (hx : A x) (hy : A y)
      (same : LabelProfiles.Same (Probes.probe f reader P) ρ (Probes.bound d) x y)
      (hit : F x) : F y := by
    let X : Point f ρ := ⟨x,hx.1⟩
    let Y : Point f ρ := ⟨y,hy.1⟩
    exact (meaning Y).mpr ⟨hy.2,(onLevel f P ρ tail X Y (descend x hx.2) (descend y hy.2)
      same).mp ((meaning X).mp hit).2⟩
  obtain ⟨i,read⟩ := LabelProfiles.encode (Probes.probe f reader P) ρ dA dF
    (Probes.bound d) move
  obtain ⟨z,hz,row⟩ := Intersections.rows f reader T ρ tr p hp pos i a.val a.property
  refine ⟨⟨z,hz⟩,fun x => (row x.val).trans ?_⟩
  constructor
  · rintro ⟨e,_,test⟩
    exact (meaning x).mp ((read x.val ⟨x.property,e⟩).mp test)
  · intro h
    exact ⟨h.1,x.property,(read x.val ⟨x.property,h.1⟩).mpr ((meaning x).mpr h)⟩

include tr hp pos in
theorem instanceAt (q : B.Fm) (hq : q ∈ rawTenMatrices) :
    B.Valid (relation f P ρ) (B.ZAx.sep q).form ↔
      ∀ θ k, ∃ d, Tail f P ρ q θ k d := by
  refine ⟨ofSeparation f P ρ tr p hp pos q,?_⟩
  intro h
  apply Quotient.rawValidOfSlices q
  intro θ a
  exact slice f P ρ tr p hp pos q hq θ a (h θ a.val)

include tr hp pos in
theorem ten :
    RawTenSeparation (relation f P ρ) ↔
      ∀ q ∈ rawTenMatrices, ∀ θ k, ∃ d, Tail f P ρ q θ k d :=
  ⟨fun h q hq => (instanceAt f P ρ tr p hp pos q hq).mp (h q hq),
   fun h q hq => (instanceAt f P ρ tr p hp pos q hq).mpr (h q hq)⟩

#print axioms onLevel
#print axioms ofSeparation
#print axioms slice
#print axioms instanceAt
#print axioms ten
end LTF.TOP2.ProfileCut

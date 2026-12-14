import LTF.TOP2.TagAdmit

/-!
# The certified domain at the eight trial parameters

The extra witness in the upper test is the certificate bitset.
At a marked label its two payload entries are read literally,
with the edge compared on the whole old domain. An unmarked,
nonnumeric label needs three distinct certified members.
-/
namespace LTF.TOP2.TagAdmit
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path data)
open LTF.L1.Rows (un rel atUn atRel)
open LTF.H6.Names.Code (alt sat_alt digit sat_digit)
open LTF.TOP2.TagLevel (reader)
open LTF.TOP2.Intersections (combine)

variable {M : Type} [Ops M] {n : Nat}

private def tailF (x y : Term n) : Term n :=
  let zero := G.UnitPA.pack (n := n) (.num 0) (.num 0)
  let suffix := G.UnitPA.pack (.num 0) (G.UnitPA.pack (.num 0) zero)
  G.UnitPA.pack (.num 3) (G.UnitPA.pack x (G.UnitPA.pack y suffix))

def shapeF (z x y : Term n) : Form n :=
  .ex (.ex (.ex (.eq z.lift.lift.lift
    (G.UnitPA.pack (G.UnitPA.pack (.var 2) (tailF x.lift.lift.lift y.lift.lift.lift))
      (G.UnitPA.pack (.num 1) (G.UnitPA.pack (.var 1) (.var 0)))))))

theorem shapeAt (σ : Fin n → M) (z x y : Term n) :
    sat σ (shapeF z x y) ↔ Shape (val σ z) (val σ x) (val σ y) := by
  simp only [shapeF,sat_ex,sat,tailF,G.UnitPA.pack,val,val_lift] <;> rfl

/-- The original slots follow the candidate, bitset and named point.
Under the two child binders z is slot two and the bitset is three.
The universal row comparison shifts both once more. -/
private def smallF (U : Form 9) (E : Form 10) : Form 11 :=
  let row : Form 14 := .imp (un 6 U 0)
    (.iff (rel 6 E 0 3) (alt (.eq (.var 0) (.var 2)) (.eq (.var 0) (.var 1))))
  .ex (.ex (.and (shapeF (.var 2) (.var 1) (.var 0))
    (.and (digit (.var 3) (.var 1)) (.and (digit (.var 3) (.var 0)) (.all row)))))

private def manyF (E : Form 10) : Form 11 :=
  let hits : Form 14 := .and (rel 6 E 2 3) (.and (rel 6 E 1 3) (rel 6 E 0 3))
  let distinct : Form 14 := .and (.neg (.eq (.var 2) (.var 1)))
    (.and (.neg (.eq (.var 2) (.var 0))) (.and (.neg (.eq (.var 1) (.var 0))) hits))
  let checked : Form 14 := .and (digit (.var 4) (.var 2))
    (.and (digit (.var 4) (.var 1)) (.and (digit (.var 4) (.var 0)) distinct))
  .and (.neg (.ex (.ex (shapeF (.var 2) (.var 1) (.var 0)))))
    (.ex (.ex (.ex checked)))

private def ruleF (U : Form 9) (E : Form 10) : Form 11 :=
  alt (.ex (.eq (.var 1) (G.UnitPA.pack (.num 0) (.var 0)))) (alt (smallF U E) (manyF E))

variable (f P : Form 10) (ρ : Fin 8 → M)

def edgeForm (f P : Form 10) : Form 10 :=
  (Guard.guarded f (combine f reader (Probes.test f reader P))).edge

def certificate (f P : Form 10) : Form 10 :=
  let U := (data f reader).old
  .all (.imp (digit (.var 1) (.var 0)) (.and (un 3 U 0) (ruleF U (edgeForm f P))))

def domain (f P : Form 10) : Form 9 :=
  .ex (.and (certificate f P) (digit (.var 0) (.var 1)))

private theorem ruleAt (w s z : M) :
    sat (ext z (ext s (ext w ρ))) (ruleF (data f reader).old (edgeForm f P)) ↔
      Rule f P ρ (bit s) z := by
  simp only [ruleF,smallF,manyF,sat_alt,sat_ex,sat_and,sat_iff,shapeAt,sat_digit,
    atUn 6,atRel 6,sat]
  <;> rfl

theorem goodAt (w s : M) :
    sat (ext s (ext w ρ)) (certificate f P) ↔ Good f P ρ s := by
  simp only [certificate,sat,sat_digit,sat_and,atUn 3,ruleAt] <;> rfl

theorem admitAt (w : M) : sat (ext w ρ) (domain f P) ↔ Admit f P ρ w := by
  simp only [domain,sat_ex,sat_and,goodAt,sat_digit] <;> rfl

theorem fits :
    TagTest.Fits (domain f P) (edgeForm f P) ρ (Admit f P ρ) (edge f P ρ) :=
  ⟨admitAt f P ρ,fun _ _ => Iff.rfl⟩

theorem admitDef : Definable (Admit f P ρ) := by
  have eq : Admit f P ρ = fun w => sat (ext w ρ) (domain f P) :=
    funext fun w => propext (admitAt f P ρ w).symm
  rw [eq]
  exact I.Translate.PAInd.definableAt ρ (domain f P)

variable [IsPA M]

/-- Intersect the family with the certificate condition before
taking its minimum on the original levels. -/
theorem definableMinimum (tr : sat ρ trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) (first path))
    {D : M → Prop} (dD : Definable D) (x : Point f P ρ) (dx : D x.val) :
    ∃ y : Point f P ρ, D y.val ∧ ∀ z : Point f P ρ, relation f P ρ z y → ¬ D z.val := by
  have d : Definable (fun u => Admit f P ρ u ∧ D u) := dp_and (admitDef f P ρ) dD
  obtain ⟨y,⟨hy,dy⟩,minimal⟩ := TagLevel.definableMinimum f P ρ tr p hp d
    (toOld f P ρ x) ⟨x.property,dx⟩
  exact ⟨⟨y.val,hy⟩,dy,fun z e dz => minimal (toOld f P ρ z) e ⟨z.property,dz⟩⟩

theorem well (tr : sat ρ trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) (first path)) (x : Point f P ρ) :
    G.W (relation f P ρ) x := by
  rintro ⟨s,xs,fall⟩
  have d : Definable (fun y => edge f P ρ y s.val) :=
    app₂ (LabelProfiles.binary (edgeForm f P) ρ) (dt_var 0) (dt_const s.val)
  obtain ⟨y,ys,minimal⟩ := definableMinimum f P ρ tr p hp d x xs
  obtain ⟨z,zs,zy⟩ := fall y ys
  exact minimal z zy zs

#print axioms shapeAt
#print axioms goodAt
#print axioms admitAt
#print axioms fits
#print axioms admitDef
#print axioms definableMinimum
#print axioms well
end LTF.TOP2.TagAdmit

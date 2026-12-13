import LTF.H6.Congruence
import LTF.H6.FreeLogic
import LTF.H6.ToFree

/-! Equality substitution for the normalized output of the graph.
The code presented to Free.Positive is explicit. The result below
does not identify it with the unnormalized truth predicate. -/
namespace LTF.H6.Norm
open Laver.Arith
open LTF.A.Model
open Diagonal (atom Lookup)
open Choice (atomT Choices)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
  {D : M → Prop} {W : Choices M} {e x y a d c : M}

def substitution (x y a d : M) := atom 3 (atom 0 x y) (atom 3 a d)

theorem substAt (tr : Paired x y a d)
    (f : Graph (num 0) e (substitution x y a d) c) :
    Free.Positive D W c e := by
  obtain ⟨i,j,rfl,s,t⟩ := f.imp
  obtain ⟨u,v,rfl,sx,sy⟩ := s.eq
  obtain ⟨m,o,rfl,ga,gd⟩ := t.imp
  obtain ⟨r,hr⟩ := Diagonal.existsLookup e x
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e y
  by_cases h : r = z
  · subst z
    obtain rfl := coincide tr ⟨r,hr,hz⟩ ga gd
    intro b
    refine ⟨num 0,num 0,Free.zeroMask D W b,?_⟩
    intro w k
    exact ⟨fun _ => trivial,fun _ => k.1.imp.mpr (fun _ => k.1.right.imp.mpr id)⟩
  · have neg : Free.Negative D W (atom 0 u v) e :=
      Free.ofNegative ((BoolSigns.eqRealized (Aliases.value sx hr) (Aliases.value sy hz)).no h)
    intro b
    obtain ⟨p,s,mask,force⟩ := neg b
    refine ⟨p,s,mask,?_⟩
    intro w k
    have lo := lt_trans (Choice.leftSmall 3 (atom 0 u v) (atom 3 m o)) (lt_succ_self _)
    exact ⟨fun _ => trivial,fun _ => k.1.imp.mpr (fun q =>
      ((force w (k.atCode lo)).mp q).elim)⟩

/-- At every assignment a normalized sign is exhibited, together with
a graph certificate for that output. Uniqueness is proved in NormUnique. -/
def signed (w : Form 4) (h c : Term n) : Form n :=
  .all (.ex (.and (graphF (.num 0) (.var 1) c.lift.lift (.var 0))
    (Free.positiveF w h.lift.lift (.var 0) (.var 1))))

def substT (x y a d : Term n) := atomT 3 (atomT 0 x y) (atomT 3 a d)

theorem sat_signed (ρ : Fin n → M) (w : Form 4) (h c : Term n) :
    sat ρ (signed w h c) ↔ ∀ e, ∃ d, Graph (num 0) e (val ρ c) d ∧
      Free.Positive (Tower.names (val ρ h)) (Choice.chart w) d e := by
  simp only [signed,sat,sat_ex,sat_and,sat_graph,Free.sat_positive,val_lift]
  <;> rfl

theorem substitutionPA (w : Form 4) (h x y a d : Term n) :
    Proof [] (.imp (pairedF x y a d) (signed w h (substT x y a d))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,sat_paired,sat_signed]
  intro tr e
  obtain ⟨q,g⟩ := total e (val ρ (substT x y a d)) (num 0)
  exact ⟨q,g,substAt tr g⟩

/-- Lifting a simultaneous replacement through a genuine binder. -/
theorem Paired.all (h : Paired x y a d) {i : M} (a₀ : x ≠ i) (b₀ : y ≠ i) :
    Paired x y (atom 4 i a) (atom 4 i d) := by
  obtain ⟨t,r,g⟩ := h
  obtain ⟨s,one⟩ := Diagonal.singleton (atom 4 i a) (atom 4 i d)
  obtain ⟨u,m⟩ := Join.combine t s
  refine ⟨u,(m _ _).mpr (.inr ((one _ _).mpr ⟨rfl,rfl⟩)),?_⟩
  intro c q w
  rcases (m _ _).mp w with z|z
  · rcases g c q z with k|⟨j,k,l,v,p|⟨p,q,r⟩|⟨p,q,r,b⟩⟩|⟨j,k,l,p,q,r,b,v⟩
    · exact .inl k
    · exact .inr (.inl ⟨j,k,l,v,.inl p⟩)
    · exact .inr (.inl ⟨j,k,l,v,.inr (.inl ⟨p,q,(m _ _).mpr (.inl r)⟩)⟩)
    · exact .inr (.inl ⟨j,k,l,v,.inr (.inr ⟨p,q,(m _ _).mpr (.inl r),
        (m _ _).mpr (.inl b)⟩)⟩)
    · exact .inr (.inr ⟨j,k,l,p,q,r,b,(m _ _).mpr (.inl v)⟩)
  · obtain ⟨rfl,rfl⟩ := (one _ _).mp z
    exact .inr (.inr ⟨i,a,d,rfl,rfl,a₀,b₀,(m _ _).mpr (.inl r)⟩)

theorem Paired.member {i : M} (h : x ≠ i) :
    Paired x y (atom 1 i x) (atom 1 i y) := by
  obtain ⟨s,one⟩ := Diagonal.singleton (atom 1 i x) (atom 1 i y)
  refine ⟨s,(one _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro c q z
  obtain ⟨rfl,rfl⟩ := (one _ _).mp z
  exact .inr (.inl ⟨i,x,i,y,.inl ⟨.inr ⟨Ne.symm h,rfl⟩,.inl ⟨rfl,rfl⟩,
    .inr ⟨rfl,rfl⟩⟩⟩)

/-- Regression: equality may be used in the member target under an
arbitrary distinct quantifier. All three indices are PA terms. -/
theorem insidePA (w : Form 4) (h x y i : Term n) :
    Proof [] (.imp (.neg (.eq x i)) (.imp (.neg (.eq y i))
      (signed w h (substT x y (atomT 4 i (atomT 1 i x)) (atomT 4 i (atomT 1 i y)))))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,sat,sat,sat,sat,sat,sat_signed]
  intro hx hy e
  let l := atomT 4 i (atomT 1 i x)
  let r := atomT 4 i (atomT 1 i y)
  obtain ⟨q,g⟩ := total e (val ρ (substT x y l r)) (num 0)
  exact ⟨q,g,substAt ((Paired.member hx).all hx hy) g⟩

#print axioms substitutionPA
#print axioms insidePA
end LTF.H6.Norm

import LTF.GROWTH.Select
import LTF.GROWTH.Assembly

/-! The geometric part of the small trial only has to work at the
special scales, with an explicit budget for the initial edges.
It need not reason about eventual growth or select a scale. -/
namespace LTF.GROWTH.Scale
open LTF.A.Model

variable {M : Type} [Ops M]

def delta (H : M) := S (mul H (pow (num 2) H))
def cost (H : M) := mul (delta H) (S H)
def width (b d : M) := add (num 32) (add b d)

/-- Here b will be the (r+2)-th point of the orbit of row one.
It is chosen at a fixed length and height, before the input k. -/
def Build (l H b : M) :=
  ∀ m k s, le (num 32) (size m) → lt b (size m) →
    le (mul k (cost H)) (pow (num 2) (size m)) →
    Least (S (mul (size m) b)) s →
    ∃ η : Fin 33 → M, Trial.Realizes η l ∧ η 27 = H ∧
      Trial.Fits η k ∧ η 26 = s

def Geometry : Prop :=
  ∀ (A : Type) [Ops A] [IsPA A], sat (M := A) Fin.elim0 LaverReflection.LT →
    ∀ l H : A, lt (num 0) l → lt (num 5) H → le l H →
      ∃ b : A, lt (num 0) b ∧ Build l H b

variable [IsPA M] {k l H b W t : M}

theorem Build.room (g : Build l H b)
    (period : sat (M := M) Fin.elim0 LaverReflection.LT)
    (pos : lt (num 0) b) (big : le (num 32) W)
    (wb : le b W) (wd : le (cost H) W)
    (hk : le (cutoff W b) k) (qt : Least k t) :
    ∃ η : Fin 33 → M, Trial.Realizes η l ∧ η 27 = H ∧
      (∀ x, le x k → Trial.Fits η x) ∧ lt (η 26) t := by
  obtain ⟨m,p⟩ := select pos big wb wd hk
  obtain ⟨s,level⟩ := least_of_LT period (S (mul (size m) b))
  obtain ⟨η,ok,height,fit,eq⟩ := g m k s p.large p.covers p.room level
  exact ⟨η,ok,height,fun _ hx => Trial.earlier fit hx,eq.symm ▸ p.below level qt⟩

theorem fixedHeight (l : M) : ∃ H, lt (num 5) H ∧ le l H ∧ (H = num 6 ∨ H = l) := by
  rcases lt_trichotomy (num 5) l with hi | eq | lo
  · exact ⟨l,hi,le_refl _,.inr rfl⟩
  · exact ⟨num 6,num_lt.mpr (by decide),.inl (eq ▸ num_lt.mpr (by decide)),.inl rfl⟩
  · have h : lt (num 5 : M) (num 6) := num_lt.mpr (by decide)
    exact ⟨num 6,h,.inl (lt_trans lo h),.inl rfl⟩

theorem smallOfGeometry (g : Geometry) : SmallTrial := by
  intro A _ _ period n pos
  obtain ⟨h,large,lo,_⟩ := fixedHeight n
  obtain ⟨a,ha,trial⟩ := g A period n h pos large lo
  let W := width a (cost h)
  have wa : le a W := le_trans (le_add_right _ _) (le_add_left _ _)
  have wd : le (cost h) W := le_trans (le_add_left _ _) (le_add_left _ _)
  refine ⟨cutoff W a,zero_lt_succ _,?_⟩
  intro i hi u q
  obtain ⟨η,ok,_,fits,small⟩ := trial.room period ha (le_add_right _ _) wa wd hi q
  exact ⟨η,ok,fits _ (le_refl _),small⟩

theorem bound (f : FiniteWitness) (g : Geometry) :
    Laver.Arith.PA (Bound LaverReflection.prfTE) :=
  pureBound f (smallOfGeometry g)

#print axioms Build.room
#print axioms smallOfGeometry
#print axioms bound
end LTF.GROWTH.Scale

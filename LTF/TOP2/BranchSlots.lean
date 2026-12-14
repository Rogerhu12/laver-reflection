import LTF.TOP2.BranchFresh
import LTF.TOP2.LanguagePrice

/-!
# Installing a named universal counterexample

The point has a time, a column and one assignment. In the orbit
notation, take read = Env.At d b, allowed = P.ok, valid = Env.Good P d b.
The fields get, legal, single and put are Good.get, Good.ok,
Good.unique and Env.install p. At a fixed time and column the new
point is obtained by replacing arg and valid alone.

The given counterexample need only occur at some edit of the bound
slot. The installation below changes the designated name slot in the
original point. The intermediate point is used to compare the two
assignments at the same time and on the same row.
-/
namespace LTF.TOP2.Branch
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)

namespace Raw
variable {M : Type} [Ops M] [IsPA M]
  {i j : Nat} {p q : Fm} {θ η : Nat → M}

/-- Equal addresses of universal requests give the same instance
at each name, including a name larger than the old cutoff. -/
theorem sameInstance (h : address (.all i p) θ = address (.all j q) η) (x : M) :
    address p (setAt θ i x) = address q (setAt η j x) := by
  change atom 2 (num (Fm.all i p).code)
      (SourcePA.block (fun k : Fin (span (.all i p)) => θ k.val)) =
    atom 2 (num (Fm.all j q).code)
      (SourcePA.block (fun k : Fin (span (.all j q)) => η k.val)) at h
  obtain ⟨_,e,b⟩ := components.mp h
  have eq : Fm.all i p = Fm.all j q := Fm.code_inj.mp (num_inj.mp e)
  cases eq
  have v := SourcePA.block_inj b
  exact congrFun (Compile.congrInstance p i (θ := θ) (η := η)
    (fun k hk => congrFun v ⟨k,hk⟩)) x

theorem sameBody (h : address (.all i p) θ = address (.all j q) η) :
    run p (setAt θ i (counter (address (.all i p) θ))) =
      run q (setAt η j (counter (address (.all j q) η))) := by
  rw [h]
  exact determined (sameInstance h _)

end Raw

namespace Slots
open LTF.TOP2.Price (Prefix Closed)

structure Layout (M W : Type) [Ops M] where
  width : M
  time : W → M
  col : W → M → M
  arg : W → M
  read : M → M → M → Prop
  valid : M → M → Prop
  allowed : M → M → Prop
  here : ∀ w, valid (col w (num 0)) (arg w)
  point : ∀ w e, valid (col w (num 0)) e →
    ∃ u, time w = time u ∧ col w = col u ∧ arg u = e
  get : ∀ {t e i}, valid t e → lt i width → ∃ x, read e i x
  legal : ∀ {t e i x}, valid t e → read e i x → allowed t x
  single : ∀ {t e i x y}, valid t e → read e i x → read e i y → x = y
  put : ∀ {t e i x}, valid t e → lt i width → allowed t x →
    ∃ f, valid t f ∧ (∀ j, j ≠ i → ∀ y, read e j y ↔ read f j y) ∧ read f i x

variable {M W : Type} [Ops M] (R : Layout M W)
    {w u z : W} {X Y a n : M} {body named : W → Prop}

def Change (i : M) (w u : W) :=
  R.time w = R.time u ∧ R.col w = R.col u ∧
  ∀ j, j ≠ i → ∀ y, R.read (R.arg w) j y ↔ R.read (R.arg u) j y

def Rename (X Y : M) (z w : W) :=
  Change R X z w ∧ ∀ y, R.read (R.arg z) X y ↔ R.read (R.arg w) Y y

theorem reverse (e : Change R X w u) : Change R X u w :=
  ⟨e.1.symm,e.2.1.symm,fun j h y => (e.2.2 j h y).symm⟩

private theorem writeAt (w : W) (h : lt X R.width) {x : M}
    (ok : R.allowed (R.col w (num 0)) x) :
    ∃ u, Change R X w u ∧ R.read (R.arg u) X x := by
  obtain ⟨f,good,other,hit⟩ := R.put (R.here w) h ok
  obtain ⟨u,t,c,e⟩ := R.point w f good
  refine ⟨u,⟨t,c,?_⟩,?_⟩
  · rw [e]
    exact other
  · rw [e]
    exact hit

private theorem common {x : M} (l : R.read (R.arg w) X x) (r : R.read (R.arg u) Y x) :
    ∀ y, R.read (R.arg w) X y ↔ R.read (R.arg u) Y y := by
  intro y
  exact ⟨fun e => by rw [R.single (R.here w) e l]; exact r,
    fun e => by rw [R.single (R.here u) e r]; exact l⟩

/-- Copy the counterexample value from X to the designated Y.
The new point f changes only Y relative to w. The bridge z changes
only Y relative to the counterexample u, and agrees with f off X. -/
theorem bridge (hx : lt X R.width) (hy : lt Y R.width) (ne : X ≠ Y)
    (old : Change R X w u) :
    ∃ f z, Change R Y w f ∧ Change R Y u z ∧ Rename R X Y z f := by
  obtain ⟨x,source⟩ := R.get (R.here u) hx
  have ok := R.legal (R.here u) source
  have also : R.allowed (R.col w (num 0)) x := by rw [old.2.1]; exact ok
  obtain ⟨f,newF,hitF⟩ := writeAt R w hy also
  obtain ⟨z,newZ,hitZ⟩ := writeAt R u hy ok
  refine ⟨f,z,newF,newZ,⟨newZ.1.symm.trans (old.1.symm.trans newF.1),
    newZ.2.1.symm.trans (old.2.1.symm.trans newF.2.1),?_⟩,
    common R ((newZ.2.2 X ne x).mp source) hitF⟩
  intro j hj y
  by_cases h : j = Y
  · subst j
    exact common R hitZ hitF y
  · exact (newZ.2.2 j h y).symm.trans
      ((old.2.2 j hj y).symm.trans (newF.2.2 j h y))

/-- The reverse direction reinstalls the value of Y at X. -/
theorem namedNeg (hx : lt X R.width) (hy : lt Y R.width)
    (ren : ∀ {z f}, Rename R X Y z f → (body z ↔ named f))
    (hit : named w) : ∃ u, Change R X w u ∧ body u := by
  obtain ⟨x,read⟩ := R.get (R.here w) hy
  obtain ⟨u,change,value⟩ := writeAt R w hx (R.legal (R.here w) read)
  exact ⟨u,change,(ren ⟨reverse R change,common R value read⟩).mpr hit⟩

theorem install (hx : lt X R.width) (hy : lt Y R.width) (ne : X ≠ Y)
    (off : ∀ {u z}, Change R Y u z → body u → body z)
    (ren : ∀ {z f}, Rename R X Y z f → (body z ↔ named f))
    (hit : ∃ u, Change R X w u ∧ body u) :
    ∃ f, Change R Y w f ∧ named f := by
  obtain ⟨u,old,answer⟩ := hit
  obtain ⟨f,z,a,b,e⟩ := bridge R hx hy ne old
  exact ⟨f,a,(ren e).mp (off b answer)⟩

variable {step : M → W → W → Prop} {P trial : W → Prop}
    {yes request : M → W → Prop}

/-- The argument lift is the first projection of Changes.lift.
The argument split is Reject.branch for the original counter test
and the positive universal. No extra step is spent on naming. -/
theorem price (hx : lt X R.width) (hy : lt Y R.width) (ne : X ≠ Y)
    (off : ∀ {u z}, Change R Y u z → body u → body z)
    (ren : ∀ {z f}, Rename R X Y z f → (body z ↔ request a f))
    (read : ∀ w, trial w ↔ ∃ u, Change R X w u ∧ body u)
    (keep : ∀ {w f}, Change R Y w f → Prefix P yes request a w → Prefix P yes request a f)
    (lift : ∀ {w v f}, step n w v → Change R Y w f → ∃ t, step n f t)
    (split :
      Closed step n (fun w => Prefix P yes request a w ∧ trial w) →
      Closed step n (fun w => Prefix P yes request a w ∧ yes a w) →
      Closed step (S n) (Prefix P yes request a))
    (pos : Closed step n (fun w => Prefix P yes request a w ∧ yes a w))
    (neg : Closed step n (fun w => Prefix P yes request a w ∧ request a w)) :
    Closed step (S n) (Prefix P yes request a) := by
  refine split ?_ pos
  intro w v path both
  obtain ⟨f,change,atF⟩ := install R hx hy ne off ren ((read w).mp both.2)
  obtain ⟨t,later⟩ := lift path change
  exact neg later ⟨keep change both.1,atF⟩

#print axioms bridge
#print axioms price
end Slots
end LTF.TOP2.Branch

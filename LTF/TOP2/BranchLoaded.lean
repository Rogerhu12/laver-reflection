import LTF.TOP2.BranchCells
import LTF.TOP2.BranchDemand
import LTF.TOP2.LanguageDispatch

/-!
# Atomic laws of the same signed decision table

At the final point y use one row j from y.src. For an atomic code c,
compose Good.pos hd hc y row src with Env.eqAt or Env.memAt at
y.active (le_of_lt (affordable hd hc)) row src. These are exactly
the two readings used below. In the name interpretation the column
parameter of Names.member is ignored. The two cases of Depth.view
give Label for each admitted value.

The same bit vector u used for the formula clauses passes all the
atomic checks. There is no new choice of assignment or sign table.
-/
namespace LTF.TOP2.Branch.Cells
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.LA2.Checker (equal)
open LTF.H6.Names (mem)
open Slots (Layout)
open Raw (name Cmd positive negative request)
variable {M W : Type} [Ops M] {k u : M} {x y : W}
    {ps : List Fm} {pos neg : M → W → Prop} {ρ : Fin 8 → M}

def args (i j : M) := fun n : Nat => if n = 0 then i else j

theorem equalityCmd (hp : Fm.eq 0 1 ∈ ps) (i j : M) :
    Cmd ps (atom 0 i j) (equal (name i) (name j)) :=
  Raw.cmd hp (args i j)

theorem memberCmd (hp : Fm.mem 0 1 ∈ ps) (i j : M) :
    Cmd ps (atom 1 i j) (LTF.H.pack 1 [name i,name j]) :=
  Raw.cmd hp (args i j)

variable [IsPA M] (R : Layout M W)

theorem assignment (room : R.width = Demand.depth ps ρ k) (y : W) :
    ∃ f : M → M, ∀ i, lt i k → R.read (R.arg y) (name i) (f i) := by
  have chooseAt (i : M) : ∃ z, lt i k → R.read (R.arg y) (name i) z := by
    by_cases h : lt i k
    · have low : lt (name i) R.width := by
        rw [room]
        exact lt_of_lt_of_le (Raw.slotName (ext k ρ) (.var 0) h)
          (Raw.belowReserve (ext k ρ) (.var 0) ps)
      obtain ⟨z,read⟩ := R.get (R.here y) low
      exact ⟨z,fun _ => read⟩
    exact ⟨num 0,fun l => (h l).elim⟩
  exact ⟨fun i => Classical.choose (chooseAt i),fun i => Classical.choose_spec (chooseAt i)⟩

theorem loaded (room : R.width = Demand.depth ps ρ k)
    (eqIn : Fm.eq 0 1 ∈ ps) (memIn : Fm.mem 0 1 ∈ ps)
    (s : Price.Signed (positive ps pos) (negative ps neg) (request ps neg) x y k u)
    (labels : ∀ a, R.allowed (R.col y (num 0)) a → Label a)
    (eqAt : ∀ i j, lt (equal i j) R.width →
      (pos (equal i j) y ↔ ∃ a, R.read (R.arg y) i a ∧ R.read (R.arg y) j a))
    (memAt : ∀ i j, lt (LTF.H.pack 1 [i,j]) R.width →
      (pos (LTF.H.pack 1 [i,j]) y ↔
        ∃ a b, R.read (R.arg y) i a ∧ R.read (R.arg y) j b ∧ mem a b)) :
    Equalities k (bit u) ∧ AcyclicPair k (bit u) := by
  obtain ⟨f,read⟩ := assignment R room y
  have useAt {a c : M} (test : Cmd ps a c) (h : lt a k) :
      lt c R.width ∧ (bit u a ↔ pos c y) := by
    constructor
    · rw [room]
      exact test.low (ext k ρ) (.var 0) h
    have yes := (s.last a h).1
    rw [Raw.positiveAt pos test] at yes
    exact yes
  have same {i a : M} (l : lt i k) (g : R.read (R.arg y) (name i) a) :
      f i = a := R.single (R.here y) (read i l) g
  refine checkAt f (fun i h => labels _ (R.legal (R.here y) (read i h))) ?_ ?_
  · intro i j h
    obtain ⟨l,r⟩ := low h
    obtain ⟨small,yes⟩ := useAt (equalityCmd eqIn i j) h
    refine (yes.trans (eqAt _ _ small)).trans ?_
    constructor
    · rintro ⟨a,p,q⟩
      exact (same l p).trans (same r q).symm
    · intro e
      exact ⟨f i,read i l,e.symm ▸ read j r⟩
  · intro i j h
    obtain ⟨l,r⟩ := low h
    obtain ⟨small,yes⟩ := useAt (memberCmd memIn i j) h
    refine (yes.trans (memAt _ _ small)).trans ?_
    constructor
    · rintro ⟨a,b,p,q,t⟩
      rw [same l p,same r q]
      exact t
    · exact fun t => ⟨f i,f j,read i l,read j r,t⟩

#print axioms assignment
#print axioms loaded
end LTF.TOP2.Branch.Cells

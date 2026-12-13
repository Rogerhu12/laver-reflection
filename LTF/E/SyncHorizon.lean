import LT.Sync
import LTF.E.Horizon

/-! Splitting an existing synchronous chain into the old edge, an arbitrary
later query and the exact finite segment used for comparison. -/

namespace LTF.E
open Laver Laver.Columns

variable {s H len P b k g c : Nat} {B : Col} {T : Nat → Col}
    {D : Type} {M : Slots s (B H+1) D} {p : D}

/-- The source is independent of the query position k and of all inputs. -/
def origin (T : Nat → Col) (P : Nat) (p : D) (c : Nat) : Source D :=
  ⟨T 0,T 1,P,p,c⟩

def lastIndex (k g : Nat) := k + 1 + distance g + 3 + (g+2)

def qualifiedIndex (k g : Nat) := lastIndex k g + 2

def qualificationCost (g : Nat) := 1 + distance g + 3 + (g+2) + 2

theorem qualifiedIndex_eq (k g : Nat) :
    qualifiedIndex k g = k + qualificationCost g := by
  unfold qualifiedIndex lastIndex qualificationCost
  omega

theorem qualificationCost_eq (g : Nat) : qualificationCost g = 17*g+24 := by
  unfold qualificationCost distance
  omega

theorem syncOrigin (sy : Sync s H len B P T) (hp : M.ok (T 0 0) p) (hc : c < T 0 0)
    (hh : b ≤ H) (hl : 1 ≤ len) : Source.Valid M b (origin T P p c) := by
  refine ⟨(frontOf (sy.usable 0 (Nat.zero_le _))).cut hh,
    (frontOf (sy.usable 1 hl)).cut hh,
    (sy.edges 0 hl).before hh (Nat.zero_le _),⟨sy.row,sy.member⟩,?_,hp,hc⟩
  exact fun i _ => congrFun (sy.move 0 hl) i

/-- Every permitted query index uses the same first edge for its source.
The middle chain starts one column after the query. -/
theorem syncHorizon (sy : Sync s H len B P T) (hp : M.ok (T 0 0) p) (hc : c < T 0 0)
    (hb : 2 ≤ b) (hh : b < H) (hk : 2 ≤ k) (hlen : lastIndex k g ≤ len) :
    Horizon M b g (origin T P p c) (T k) (fun i => T (k+1+i))
      (T (k+1+distance g+1)) (T (k+1+distance g+2)) (fun i => T (k+1+distance g+3+i)) := by
  unfold lastIndex at hlen
  refine ⟨⟨syncOrigin sy hp hc (Nat.le_of_lt hh) (by omega),hb,hh,sy.usable 0 (Nat.zero_le _),
    sy.edges 0 (by omega), Edge.along sy.edges (i := 1) (j := k) (by omega) (by omega),
    sy.edges k (by omega), ?_, sy.edges _ (by omega),sy.edges _ (by omega),?_⟩,
    sy.edges _ (by omega),sy.usable _ (by omega),?_⟩
  · intro i hi
    exact sy.edges (k+1+i) (by omega)
  · intro i _
    exact congrFun (sy.move k (by omega)) i
  · intro i hi
    exact sy.edges (k+1+distance g+3+i) (by omega)

/-- One further edge for the two fresh commands and another for storing
the resulting qualifications. -/
theorem syncQualification (sy : Sync s H len B P T) (hp : M.ok (T 0 0) p) (hc : c < T 0 0)
    (hb : 2 ≤ b) (hh : b < H) (hk : 2 ≤ k) (hlen : qualifiedIndex k g ≤ len) :
    Horizon M b g (origin T P p c) (T k) (fun i => T (k+1+i))
      (T (k+1+distance g+1)) (T (k+1+distance g+2)) (fun i => T (k+1+distance g+3+i)) ∧
    Edge s H (T (lastIndex k g)) (T (lastIndex k g+1)) ∧
    Edge s H (T (lastIndex k g+1)) (T (qualifiedIndex k g)) := by
  unfold qualifiedIndex at hlen
  exact ⟨syncHorizon sy hp hc hb hh hk (by omega), sy.edges _ (by omega),
    sy.edges _ (by omega)⟩

end LTF.E

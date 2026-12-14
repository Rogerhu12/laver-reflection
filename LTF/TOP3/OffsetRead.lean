import LTF.TOP3.OffsetOrder
import LTF.TOP2.QuotientTransfer

/-!
# A fixed membership formula at two internally indexed cuts

The finite vector of parameters is held fixed while an arithmetic
induction traverses the interval. Its coordinates are raw names.
The final formula is evaluated on the two actual subtypes.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.G.TwoLevels (Frm eval put)
open LTF.TOP2.Quotient.Compile (slot atSlot distinct finite)
variable {M : Type} [Ops M] (A : Family M) {n d : Nat} {i j t : M}

def Inclusions (t : M) (p : B.Fm) : Prop :=
  ∀ i, lt i t → A.Includes (finite (span p) p) i

theorem inclusionsOfMoves (t : M) (p : B.Fm)
    (base : ∀ v, A.Moves (num 0) (G.TwoLevels.rel 0 (finite (span p) p)) (num 0) v)
    (step : ∀ i, lt i t → A.Moves i (compareTest (finite (span p) p))
      (num 0) (fun _ => num 0)) [IsPA M] :
    A.Inclusions t p :=
  fun i hi => A.inclusion i _ base (fun k hk => step k (lt_trans hk hi))

variable [IsPA M]

theorem carry (up : A.Rises t) (f : Frm n)
    (adj : ∀ k, lt k t → A.Includes f k)
    (v : Fin n → M) (onCut : ∀ k, A.cut i (v k)) (ij : le i j) (jt : le j t) :
    eval A.edge (A.cut i) v f ↔ eval A.edge (A.cut j) v f := by
  let Q := fun k => eval A.edge (A.cut k) v f
  have dq : Definable Q := definableEval A.de A.dc f
    (i := fun e : Fin 1 → M => e 0) (v := fun _ => v)
    (dt_var 0) (fun k => dt_const (v k))
  let P := fun k => le k t → le i k → (Q i ↔ Q k)
  have dp : Definable P := by
    unfold P le
    definable
  have start : P (num 0) := by
    intro _ cmp
    rcases cmp with h|h
    · exact (not_lt_zero i h).elim
    · exact h ▸ Iff.rfl
  have step : ∀ k, P k → P (S k) := by
    intro k ih bound cmp
    rcases cmp with h|h
    · have kt := lt_of_lt_of_le (lt_succ_self k) bound
      have ik : le i k := lt_succ.mp h
      have old (b) : A.cut k (v b) :=
        A.inclAt up ik (le_of_lt (lt_trans kt (lt_succ_self t))) _ (onCut b)
      exact (ih (le_of_lt kt) ik).trans (adj k kt v old)
    · exact h ▸ Iff.rfl
  exact induction_on j dp start step jt ij

theorem holdsBetween (up : A.Rises t) {p : B.Fm} (g : A.Inclusions t p)
    (ij : le i j) (jt : le j t) (θ : Nat → A.Tag i) (η : Nat → A.Tag j)
    (eq : ∀ k, (θ k).val = (η k).val) :
    LTF.B.Fm.Holds (A.rel i) θ p ↔ LTF.B.Fm.Holds (A.rel j) η p := by
  let v := fun k : Fin (span p+1) => (θ k.val).val
  have same (k) (hk : k ≤ span p) : v (slot (span p) k) = (θ k).val := by
    unfold v
    rw [atSlot hk]
  exact (A.readFinite _ p (Nat.le_refl _) v θ same).symm.trans
    ((A.carry up (finite (span p) p) g v (fun k => (θ k.val).property) ij jt).trans
      (A.readFinite _ p (Nat.le_refl _) v η (fun k hk => (same k hk).trans (eq k))))

def embed (up : A.Rises t) (ij : le i j) (jt : le j t) (x : A.Tag i) : A.Tag j :=
  ⟨x.val,A.inclAt up ij (le_of_lt (lt_of_le_of_lt jt (lt_succ_self t))) _ x.property⟩

theorem validBelow (up : A.Rises t) {p : B.Fm} (g : A.Inclusions t p)
    (it : le i t) (ok : B.Valid (A.rel t) p) : B.Valid (A.rel i) p := by
  intro θ
  let η := A.embed up it (le_refl t) ∘ θ
  exact (A.holdsBetween up g it (le_refl t) θ η (fun _ => rfl)).mpr (ok η)

#print axioms holdsBetween
#print axioms validBelow
end LTF.TOP3.Offset.Family

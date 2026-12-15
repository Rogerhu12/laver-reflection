import LTF.TOP3.OrbitRows

/-! Dyadic observations of a table entry.  The observation at r is
computed in the original certified table with the tail of size 2^r.
Under left action by p it transports to the observation at p(r). -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table val2 val2_spec val2_bound)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_exists tail_bound)
variable {M : Type} [Ops M] [IsPA M] {s t h u v r d j k a b c p q x y z : M}
  {T : Table s t}

def Residue (T : Table s t) (r x y : M) :=
  ∀ q, Tail s q r → T.star q x = T.star q y

namespace Residue

theorem self (T : Table s t) (r x : M) : Residue T r x x := fun _ _ => rfl

theorem symm (e : Residue T r x y) : Residue T r y x :=
  fun q hq => (e q hq).symm

theorem trans (e : Residue T r x y) (f : Residue T r y z) : Residue T r x z :=
  fun q hq => (e q hq).trans (f q hq)

theorem erase (hq : Tail s q r) (a : le r (val2 s p)) (x : M) :
    T.star q (T.star p x) = T.star q x := by
  have e := (T.tail_zero hq p).mpr ((val2_spec (tail_bound hq) p).mp a)
  rw [T.ld,e,T.unit (T.star_lt ..)]

theorem divisible (T : Table s t) (hq : Tail s q r) : le r (val2 s q) :=
  (val2_spec (tail_bound hq) q).mpr ((T.tail_zero hq q).mp
    (T.tail_kill hq (le_refl q) (tail_lt hq)).2)

theorem down (e : Residue T r x y) (bound : le r s) (l : le d r) :
    Residue T d x y := by
  obtain ⟨a,ha⟩ := tail_exists bound
  intro q hq
  have v := le_trans l (divisible T ha)
  exact (erase (T := T) hq v x).symm.trans
    ((congrArg (T.star q) (e a ha)).trans (erase hq v y))

theorem move (e : Residue T r x y) (bound : le r s) (p : M) :
    Residue T (T.action p r) (T.star p x) (T.star p y) := by
  obtain ⟨a,ha⟩ := tail_exists bound
  have hit := congrArg (T.star p) (e a ha)
  rw [T.ld,T.ld p a y] at hit
  have f : le (T.action p r) (val2 s (T.star p a)) := by
    rw [T.action_spec]
    exact T.act_mono (divisible T ha)
  intro q hq
  exact (erase (T := T) hq f _).symm.trans
    ((congrArg (T.star q) hit).trans (erase hq f _))

theorem applyRow (e : Residue T r x y) (z : M) :
    Residue T r (T.star x z) (T.star y z) := by
  intro q hq
  rw [T.ld,T.ld q y z,e q hq]

theorem valLe (e : Residue T r x y) (bound : le r s) (l : le (val2 s x) r) :
    le (val2 s x) (val2 s y) := by
  obtain ⟨a,ha⟩ := tail_exists (val2_bound s x)
  have b := val2_spec (val2_bound s x)
  apply (b y).mpr
  apply (T.tail_zero ha y).mp
  rw [← e.down bound l a ha]
  exact (T.tail_zero ha x).mpr ((b x).mp (le_refl _))

theorem valEq (e : Residue T r x y) (bound : le r s) (l : le (val2 s x) r)
    (m : le (val2 s y) r) : val2 s x = val2 s y :=
  le_antisymm (e.valLe bound l) (e.symm.valLe bound m)

end Residue
#print axioms Residue.move
#print axioms Residue.valEq
end LTF.TOP3.Command

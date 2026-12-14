import LTF.TOP3.NameSingleTests

/-! The index comparison in totality is literal membership or
equality. In particular every legal index is already available. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

def indexCode (i j : M) := disj (holds i j) (equal i j)

private theorem enough (i j : M) : le (num 2) (indexCode i j) := by
  have low : lt (num 2 : M) (pow (num 2) (num 3)) := by
    rw [← num_pow]
    exact num_lt.mpr (by decide)
  exact le_trans (le_of_lt low) (le_mul_of_pos_right _ (zero_lt_succ _))

def EntryKey (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (i j a e : M) :=
  ∀ {w : World L p d} {c x y}, Load w i c → Load w j x → Load w a y → lt e d →
    Out (signs L p v hd) e w (G.Reads mem c x y)

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem key {m : Nat} (i j a : Fin m) :
    EntryKey L p v hd (num i.val) (num j.val) (num a.val)
      (num (B.ArithGraph.entry i j a).body.code) := by
  intro w c x y b l u e
  exact entryAnswer g hd f i j a b l u e

theorem indexAnswer (a : Load w i x) (b : Load w j (beta k)) (hc : lt (indexCode i j) d) :
    Out (signs L p v hd) (indexCode i j) w (∃ n, le n k ∧ x = beta n) := by
  refine Out.change ?_ indexIff
  have low := enough i j
  unfold indexCode at hc low ⊢
  obtain ⟨q,r⟩ := disjLow hc
  constructor
  · intro yes z step
    apply Test.after step low
    intro u e
    exact f.orYes hc e (yes.imp (memYes g hd q a b) (eqYes g hd r a b))
  intro no z step
  apply Test.after step low
  intro u e
  exact f.orNo hc e (memNo g hd q a b (fun h => no (.inl h)))
    (eqNo g hd r a b (fun h => no (.inr h)))

#print axioms indexAnswer
end Recursion
end LTF.TOP3.Command.Names

import LTF.TOP3.NameSingleValue

/-! Quantify over all indices below the given endpoint, including
the endpoint. Invalid indices make the implication true. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

def totalCode (j n a b q e : M) :=
  quant n (arrow (indexCode n j) (oneCode a b q e))

structure TotalSlots (i j n a b : M) : Prop where
  ineq : i ≠ n
  jne : j ≠ n
  ia : i ≠ a
  na : n ≠ a
  ib : i ≠ b
  nb : n ≠ b
  ab : a ≠ b

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem totalCore (slots : TotalSlots i j n a b)
    (r₁ : EntryKey L p v hd i n a q) (r₂ : EntryKey L p v hd i n b e)
    (ta : Load w i c) (tb : Load w j (beta k))
    (hc : lt (totalCode j n a b q e) d) :
    Out (signs L p v hd) (totalCode j n a b q e) w (SingleAt k c) := by
  unfold totalCode at hc ⊢
  have inner := subLow hc
  have body {w : World L p d} {c x : M}
      (A : Load w i c) (B : Load w j (beta k)) (t : Load w n x) :
      Out (signs L p v hd) (arrow (indexCode n j) (oneCode a b q e)) w
        ((∃ i, le i k ∧ x = beta i) → HasOne c x) := by
    have left := indexAnswer g hd f t B (argL inner)
    have right := oneAnswer g hd f slots.ia slots.na slots.ib slots.nb slots.ab
      r₁ r₂ A t (argR inner)
    exact f.outImp inner left (fun _ => right)
  constructor
  · intro yes z step
    let D := singleTest L p d i j k
    have old : D w := ⟨_,ta,tb,yes⟩
    apply Test.after step (allCost ..)
    intro v fwd
    apply f.allYesAt hc fwd old
    rintro r u v' move ⟨c,A,B,good⟩ hit
    obtain ⟨x,t⟩ := get u (varLow hc)
    have yes' : (∃ i, le i k ∧ x = beta i) → HasOne c x := by
      rintro ⟨i,l,rfl⟩
      exact good i l
    exact (body (A.alt hit slots.ineq) (B.alt hit slots.jne) t).1 yes' move
  intro bad z step
  have miss : ∃ i, le i k ∧ ¬ HasOne c (beta i) := by
    apply Classical.byContradiction
    intro none
    apply bad
    intro i l
    exact Classical.byContradiction fun h => none ⟨i,l,h⟩
  obtain ⟨x,le,fail⟩ := miss
  obtain ⟨u,hit,t⟩ := install w (varLow hc) (indexOk tb.ok le)
  have out := body (ta.alt hit slots.ineq) (tb.alt hit slots.jne) t
  apply Test.after step (allCost ..)
  intro v fwd
  apply f.allNoAt hc fwd hit
  intro z move
  exact out.2 (fun h => fail (h ⟨x,le,rfl⟩)) move

#print axioms totalCore
end Recursion
end LTF.TOP3.Command.Names

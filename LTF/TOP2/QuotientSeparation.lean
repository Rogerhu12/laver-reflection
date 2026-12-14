import LTF.TOP2.QuotientTransfer

/-!
# A literal raw separation instance for each quotient matrix

The free variable of the set-language separation scheme is slot 0.
The raw test uses the same slot and restricts it to the well-founded
names. Its other variables retain their original representatives.
-/
namespace LTF.TOP2.Quotient
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.G (W)
variable {α : Type} {r : α → α → Prop} (L : G.Level r)

def matrix (p : B.Fm) : Scoped (span p + 1) :=
  conj (Code.good ⟨0,Nat.zero_lt_succ _⟩) (Code.formula p (Compile.slot (span p)))

theorem holds_matrix (p : B.Fm) {σ : Nat → α} {θ : Nat → L.World}
    (h : Names L σ θ) (x : α) :
    Holds r (setAt σ 0 x) (matrix p).body ↔
      L.Pull (fun X => Holds L.mem (setAt θ 0 X) p) x := by
  rw [matrix,holds_conj,Code.holds_good]
  constructor
  · rintro ⟨hx,d⟩
    exact ⟨hx,(evaluate L (rebind L h 0 x hx) p).mp d⟩
  · rintro ⟨hx,d⟩
    exact ⟨hx,(evaluate L (rebind L h 0 x hx) p).mpr d⟩

theorem pullOfSeparation (p : B.Fm)
    (valid : B.Valid r (B.ZAx.sep (matrix p).body).form) (θ : Nat → L.World) :
    G.Slice r (L.Pull (fun X => Holds L.mem (setAt θ 0 X) p)) := by
  obtain ⟨σ,h⟩ := represent L θ
  intro b
  obtain ⟨d,row⟩ := separate valid σ b
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl (holds_matrix L p h x))⟩

theorem quotientSeparation (p : B.Fm)
    (valid : B.Valid r (B.ZAx.sep (matrix p).body).form) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  validOfSlices L p (fun θ =>
    L.separate (P := fun X => Holds L.mem (setAt θ 0 X) p)
      (pullOfSeparation L p valid θ))

theorem foundationOfSeparation
    (valid : B.Valid r (B.ZAx.sep (matrix (.mem 0 1)).body).form)
    (X : L.World) (ne : ∃ Z, L.mem Z X) :
    ∃ Y, L.mem Y X ∧ ∀ Z, L.mem Z Y → ¬ L.mem Z X :=
  L.foundation X (pullOfSeparation L (.mem 0 1) valid (fun _ => X)) ne

theorem goodSlice (valid : B.Valid r (B.ZAx.sep (Code.good (m := 1) 0).body).form) :
    G.Slice r (W r) := by
  intro b
  obtain ⟨d,row⟩ := separate valid (fun _ => b) b
  refine ⟨d,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  exact Code.holds_good (m := 1) (θ := setAt (fun _ => b) 0 x) 0

theorem rowsOfSeparation
    (valid : B.Valid r (B.ZAx.sep (Code.good (m := 1) 0).body).form) :
    G.Rows L.mem :=
  rowsOfGood L (goodSlice valid)

theorem updateOfSeparation (valid : ∀ p, B.Valid r (B.ZAx.sep p).form)
    {s n V i y : L.World} (src : H6.FiniteGraph.Maps L.mem s n V)
    (hi : L.mem i n) (hy : L.mem y V) :
    ∃ t, Update.IsUpdate L.mem n V s i y t := by
  refine Update.of_rows (fun {_ _} h => L.extensional h)
    (rowsOfSeparation L (valid _)) ?_ src hi hy
  intro x
  exact separate (quotientSeparation L (.neg (.eq 0 1)) (valid _)) (fun _ => x) s

#print axioms quotientSeparation
#print axioms foundationOfSeparation
#print axioms rowsOfSeparation
#print axioms updateOfSeparation
end LTF.TOP2.Quotient

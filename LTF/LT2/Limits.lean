import LTF.LT2.Tables

/-! Interpret the scope of T19 on the fixed data. The width guard
admits every PA label. Neither the syntax set nor either table has
an interpreted member, even at widths admitted by that guard. -/
namespace LTF.LT2
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)

set_option maxRecDepth 4096

theorem allWidths : Proof [] (Top.width a) :=
  .pair (upperAt 7 0) (LT3.partYes (j := 7) (B.ArithGraph.natural 6) rfl)

private theorem absent {n : Nat} (p : Form n)
    (h : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin n → M), ¬ sat ρ p) :
    Proof [] (.neg p) :=
  I.consequence fun M _ _ ρ _ => h M ρ

theorem noMember (k : Nat) (i j : Fin (8+k)) : Proof [] (.neg (Top.member a k i j)) :=
  absent _ fun _ _ _ ρ => LT3.noMem k ρ i j

/-- The variable introduced here is an arbitrary PA label. No
restriction to standard codes or well-founded labels is needed. -/
def emptyLabel (i : Fin 18) : Form 18 :=
  .all (.neg (Top.member a 11 0 i.succ))

theorem emptyAt (i : Fin 18) : Proof [] (emptyLabel i) :=
  .gen (noMember 11 0 i.succ)

/-- No ordered pair passes either entry predicate, even before
imposing the assignment and language guards. The fresh PA names
correspond to p and s in that order. -/
def noEntries (i : Fin 12) : Form 18 :=
  .all (.all (.neg (Top.part a 12 (B.ArithGraph.entry i 10 11))))

private theorem bindBoth {n : Nat} {p : Form (n+2)} (h : Proof [] p) :
    Proof [] (.all (.all p)) := .gen (.gen h)

theorem noEntriesAt (i : Fin 12) : Proof [] (noEntries i) :=
  bindBoth (n := 18) (LT3.partNo (j := 12) (B.ArithGraph.entry i 10 11) rfl)

/-- The actual table matrix and the absence of all three kinds
of members are simultaneous theorems with empty PA context. -/
theorem diagnostic : Proof []
    (.and (Top.tables a) (.and (emptyLabel 2)
      (.and (emptyLabel 1) (.and (emptyLabel 0) (.and (noEntries 8) (noEntries 9)))))) :=
  .pair allTables (.pair (emptyAt 2) (.pair (emptyAt 1)
    (.pair (emptyAt 0) (.pair (noEntriesAt 8) (noEntriesAt 9)))))

end LTF.LT2

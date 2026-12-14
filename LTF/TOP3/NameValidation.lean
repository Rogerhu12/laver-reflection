import LTF.TOP3.NameStepNo
import LTF.TOP3.NamePairsOnly

/-! All five clauses hold for the constructed recursion graph.
For a wrong final value, every alleged graph fails one of the
last four clauses, uniformly through the same time interval. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)

def checks (B₀ : Binary) (N : Ternary) (x y z f : Fin m) : M :=
  conj (label (B.ArithGraph.pairsOnly f y)) (conj (label (B.ArithGraph.totalSingle f y))
    (conj (label (B.ArithGraph.starts B₀ x f)) (conj (label (B.ArithGraph.steps N x y f))
      (label (B.ArithGraph.entry f y z)))))

theorem recursionLabel (B₀ : Binary) (N : Ternary) (i j z : Fin m) :
    (label (B.ArithGraph.recursion B₀ N i j z) : M) =
      conj (label (B.ArithGraph.natural i)) (conj (label (B.ArithGraph.natural j))
        (existsC (num m) (checks B₀ N (B.ArithGraph.u i) (B.ArithGraph.u j)
          (B.ArithGraph.u z) (B.ArithGraph.fresh m)))) := by
  simp only [B.ArithGraph.recursion,conjLabel,existsLabel]
  <;> rfl

variable {B₀ : Binary} {N : Ternary}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (rule : Recipe L p v hd B₀ N x F)
include rule

theorem validate (p₁ : lt (num 1) h) (i j q b : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) (beta (F k))) (gs : Load w (num b.val) c)
    (tab : TableOf F k c) (hc : lt (checks B₀ N i j q b) d) :
    Yes (signs L p v hd) w (checks B₀ N i j q b) := by
  unfold checks at hc ⊢
  have h := (conjLow hc).2
  have l := (conjLow h).2
  have r := (conjLow l).2
  apply f.joinYes hc
  · exact fun {_} e => pairsYes g hd f p₁ b j gs ys tab (conjLow hc).1 e
  apply f.joinYes h
  · exact fun {_} step => (totalAnswer g hd f b j gs ys (conjLow h).1).1 tab.single step
  apply f.joinYes l
  · exact fun {_} step => (startsAnswer g hd f rule i b xs gs (conjLow l).1).1 (tab.1 _ (zero_le _)) step
  apply f.joinYes r
  · exact stepsYes g hd f rule i j b xs ys gs tab (conjLow r).1
  exact fun {_} step => (entryAnswer g hd f b j q gs ys zs (conjLow r).2).1 (tab.1 _ (le_refl _)) step

theorem invalidate (i j q b : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z) (gs : Load w (num b.val) c)
    (bad : z ≠ beta (F k)) (hc : lt (checks B₀ N i j q b) d) :
    No (signs L p v hd) w (checks B₀ N i j q b) := by
  unfold checks at hc ⊢
  have h := (conjLow hc).2
  have l := (conjLow h).2
  have r := (conjLow l).2
  apply f.joinNo hc
  right
  apply f.joinNo h
  by_cases one : SingleAt k c
  · right
    apply f.joinNo l
    by_cases start : G.Reads mem c (beta (num 0)) (beta (F (num 0)))
    · right
      apply f.joinNo r
      by_cases pass : Advances F k c
      · exact .inr (fun {_} step => (entryAnswer g hd f b j q gs ys zs (conjLow r).2).2
          (fun e => bad (one.last rule.dp start pass e)) step)
      exact .inl (stepsNo g hd f rule i j b xs ys gs pass (conjLow r).1)
    exact .inl (fun {_} step => (startsAnswer g hd f rule i b xs gs (conjLow l).1).2 start step)
  exact .inl (fun {_} step => (totalAnswer g hd f b j gs ys (conjLow h).1).2 one step)

#print axioms validate
#print axioms invalidate
end LTF.TOP3.Command.Names.Recursion

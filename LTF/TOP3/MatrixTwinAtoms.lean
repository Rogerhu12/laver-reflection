import LTF.TOP3.MatrixBook
import LTF.TOP3.MatrixTwin
import LTF.TOP3.SyntaxShape

/-! Only the installed values of a pair of variable labels enter an
atomic reading. This includes a negative result for inputs with no
binary constructor of the indicated kind. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (At Coupled)
open Syntax (Aligned)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {Z : M → Prop} {w z : M}

theorem inspectPair {k : Nat}
    (first : ∀ q, At d b w x q ↔ At d b z i q)
    (second : ∀ q, At d b w y q ↔ At d b z j q) :
    inspect d b k Z (LTF.H.pack k [x,y]) (addr m n w) ↔
    inspect d b k Z (LTF.H.pack k [i,j]) (addr m n z) := by
  unfold inspect
  rw [Env.Binary.hit,Env.Binary.hit]
  exact exists_congr fun t => exists_congr fun u =>
    and_congr (first t) (and_congr (second u) Iff.rfl)

private theorem lowPair {k : Nat} (g : lt (LTF.H.pack k [x,y]) d) : lt x d ∧ lt y d :=
  ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) g,
    lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) g⟩

private theorem inspectAligned {k : Nat} (g : Aligned F m a u) (f : lt a d) (h : lt u d)
    (shape : (∃ x y, a = LTF.H.pack k [x,y]) ↔ (∃ x y, u = LTF.H.pack k [x,y]))
    (t : Coupled d b F w z) :
    inspect d b k Z a (addr i j w) ↔ inspect d b k Z u (addr i j z) := by
  by_cases yes : ∃ x y, a = LTF.H.pack k [x,y]
  · obtain ⟨x,y,rfl⟩ := yes
    obtain ⟨r,s,rfl⟩ := shape.mp ⟨x,y,rfl⟩
    exact inspectPair (t x r (lowPair f).1 (lowPair h).1 g.pairArgs.1)
      (t y s (lowPair f).2 (lowPair h).2 g.pairArgs.2)
  apply iff_of_false
  · rintro ⟨_,_,_,x,y,_,_,_,e,_⟩
    exact yes ⟨x,y,e⟩
  rintro ⟨_,_,_,x,y,_,_,_,e,_⟩
  exact yes (shape.mpr ⟨x,y,e⟩)

theorem pairedAtoms (p : Env.Finite P b) (g : Aligned F m a u) (f : lt a d) (h : lt u d) :
    Twin L (Env.slots p d) K R (num 0) (Coupled d b F)
      (atomAt L raw U d b a) (atomAt L raw U d b u) := by
  intro x _ i j w z _ _ t
  exact or_congr (inspectAligned (k := 0) g f h g.equalShape t)
    (inspectAligned (k := 1) g f h g.memberShape t)

#print axioms pairedAtoms
end LTF.TOP3.Command.Age.Matrix

import LTF.TOP3.SeparationMember

/-! The matrix of the original separation axiom. This argument
uses the raw table of the enlarged domain and not its quotient. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

def condition (n i k c : M) :=
  iffC (holds n k) (conj (holds n i) c)

def opening (n i k c : M) :=
  quant i (existsC k (quant n (condition n i k c)))

structure Indices (n i k : M) : Prop where
  first : i ≠ k
  second : i ≠ n
  third : k ≠ n

noncomputable abbrev CheckAt (L : Series T h H l) (p : Env.Finite P b)
    (v : M) (hi : lt d H) := tests L (Env.slots p d) v hi

abbrev Captures (p : Env.Finite P b) (raw : M → M → M → Prop)
    (w : Point L (Env.slots p d)) (hi : lt d H) {c : M} (hc : lt c d)
    (v a n y : M) :=
  Available p raw (hull L (Env.slots p d) (le_of_lt (affordable hi hc)) (Pos v c)) w.col H a n w.arg y

theorem signed {hi : lt d H} {hc : lt c d}
    (sel : Captures p raw w hi hc v a n y)
    (same : Unchanged (Test.top (Point.frame L (Env.slots p d)))
      ((Env.edit p d).under k) (CheckAt L p v hi c))
    (g : Following w y k n u j)
    (atX : Env.At d b u.arg n x) :
    (raw (u.col (num 0)) x (P.push j y) →
      raw (u.col (num 0)) x (P.push j a) ∧ (CheckAt L p v hi c).pos u) ∧
    (raw (u.col (num 0)) x (P.push j a) → (CheckAt L p v hi c).pos u →
      Reply P raw u.col x (P.push j y)) := by
  unfold CheckAt
  rw [testPos _ _ _ hi hc]
  apply g.check atX sel
  intro w z change
  have f := reflectOff same change
  rw [testPos _ _ _ hi hc] at f
  exact f

variable (hi : lt d H) (logic : Logic d (Test.top (Point.frame L (Env.slots p d)))
    (CheckAt L p v hi) (Env.edit p d).under)
  (g : Good L (Env.edit p d) (Env.atom L d b raw) v d)
include logic g

theorem iffPositive (lo : lt (condition n i k c) d) (distinct : Indices n i k)
    (test : Captures p raw w hi (conjLow (iffLow lo).2).2 v a n y)
    (load : Env.At d b w.arg i a)
    (same : Unchanged (Test.top (Point.frame L (Env.slots p d)))
      ((Env.edit p d).under k) (CheckAt L p v hi c))
    (orig : trackName w test.1 k n u)
    (e : Point.Step (num 5) u z) :
    (CheckAt L p v hi (condition n i k c)).pos z := by
  have l := iffLow lo
  have r := (conjLow l.2).1
  have arg : lt n d := Names.lhs (j := 1) k l.1
  apply logic.separateAt (D := trackName w test.1 k n) lo _ _ orig e
  · rintro u ⟨j,h⟩ m
    obtain ⟨x,a⟩ := Env.Good.get u.valid arg
    have f := (signed test same h a).1 ((positiveMem g hi l.1 a h.value).mp m)
    exact ⟨(positiveMem g hi r a (h.kept _ distinct.first distinct.second _ load)).mpr f.1,f.2⟩
  rintro u ⟨j,h⟩ m yes no
  obtain ⟨x,a⟩ := Env.Good.get u.valid arg
  have raw := (positiveMem g hi r a (h.kept _ distinct.first distinct.second _ load)).mp m
  exact negativeMem g hi l.1 a h.value no ((signed test same h a).2 raw yes)

#print axioms iffPositive
end LTF.TOP3.Command.Heredity

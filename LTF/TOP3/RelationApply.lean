import LTF.TOP3.RelationAtoms
import LTF.TOP3.ColumnInduction
import LTF.TOP3.WireRoom

/-! The replacement line uses two logical steps in addition to the
source formula. The actual single-line price pays for all of them.
The syntactic renaming of a variable continues to use the original
negative entry of the table. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker LTF.I.References LTF.B.HeadCheck
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h H l b d r m X v a u x y : M}
    {T : Table s t} {L : Series T h H l} {P : Slots T h M}
    {p : Finite P b} {E : Relation P r} {A : Relation P m}
    {c : Chain T h H l X}

def NegativeAt (p : Finite P b) (Sg : M → Sign (Point.frame L (slots p d)))
    (x y a u : M) :=
  ∀ (w z : Point L (slots p d)), w.time = z.time → w.col = z.col →
    Rename d b x y z.arg w.arg → (Sg u).neg w → (Sg a).neg z

theorem negativeAt {read : M → M → Prop} (g : Command.Good c.series (edit p d) read v d)
    (hd : lt d H) (evidence : ByValue c.series p d v)
    (ha : lt a d) (hu : lt u d) (w : WF a) (ok : Safe x y a) (k : Subst x y a u) :
    NegativeAt p (tests c.series (slots p d) v hd) x y a u := by
  have rel := substitutedBy g hd evidence x y a ha w ok u ((Run.substIff ..).mp k) hu
  have neg := Relates.negative g hd (carryRename p d x y) ha hu rel
  intro w z time col r no
  obtain ⟨j,row,src⟩ := w.src
  have dst : z.col = image T j (c.series.col z.time) := by rw [← time,← col,src]
  have l := succ_le_of_lt (affordable hd ha)
  have atZ := z.active l row dst
  apply (g.negative hd ha z row dst).mpr
  rw [← time] at atZ ⊢
  exact (neg _ _ _ _ atZ (w.active l row src) r).mpr ((g.negative hd hu w row src).mp no)

private theorem lineRoom (a u x y o : M) :
    le (S (S a)) (Wire.price (arrow (equal x y) (arrow a u)) o) := by
  let q := arrow (equal x y) (arrow a u)
  have head : le (S (S a)) q :=
    le_trans (Wire.succMono (succ_le_of_lt (Height.left a u)))
      (succ_le_of_lt (Height.right (equal x y) (arrow a u)))
  have size := lt_trans (fst_lt_pair q (pair (one 0 o) (num 0)))
    (lt_two_pow_self _)
  exact le_trans head (le_trans (le_of_lt size) (le_mul_of_pos_right _ (zero_lt_succ _)))

theorem instanceLine {Sg : M → Sign (Point.frame L (slots p d))}
    (f : Logic d (Test.top (Point.frame L (slots p d))) Sg (edit p d).under)
    (low : lt (arrow (quant x a) u) d) (ly : lt y d)
    (neg : NegativeAt p Sg x y a u) :
    Command.Valid (Test.top (Point.frame L (slots p d))) Sg (num 1) (arrow (quant x a) u) := by
  obtain ⟨_,g⟩ := f.all (argL low)
  apply instantiate (f.imp low) g
  intro w _ no
  have src : Good P d b (w.col (num 0)) w.arg := w.valid
  obtain ⟨e,ok,k⟩ := renamed p src (varLow (argL low)) ly
  let z : Point L (slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,ok⟩
  exact ⟨z,⟨rfl,rfl,k.1.symm⟩,trivial,neg w z rfl rfl k no⟩

theorem replacementLine {Sg : M → Sign (Point.frame c.series (slots p d))}
    (comparison : AtomicComparison c.series E)
    (q : Comparison.Traceable c.series p d v Sg)
    (f : Logic d (Test.top (Point.frame c.series (slots p d))) Sg (edit p d).under)
    (readEq : ReadsPair p Sg 0 E) (readMem : ReadsPair p Sg 1 A)
    (mem : Conflict c.series E A) (o : M)
    (h : lt (arrow (equal x y) (arrow a u)) d) (wf : WF a)
    (neg : NegativeAt p Sg x y a u) :
    Command.Valid (Test.top (Point.frame c.series (slots p d))) Sg
      (Wire.price (arrow (equal x y) (arrow a u)) o) (arrow (equal x y) (arrow a u)) := by
  have code := argL h
  have hx : lt x d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) code
  have hy : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))
    (snd_lt_pair ..)) code
  have stable : (comparison.comparison.paired p d).Bound a (Sg a) := by
    intro w z path bad
    exact comparison.formula q f readEq readMem mem a (argL (argR h)) wf path bad
  intro w₀ z₀ path₀ bad₀
  refine Closes.weaken (A := (Test.top (Point.frame c.series (slots p d))).both
    (Sg (arrow (equal x y) (arrow a u))).neg) ?_ (lineRoom a u x y o) path₀ bad₀
  apply (f.imp h).introduce
  apply (f.imp (argR h)).introduce
  rintro w t path ⟨⟨⟨_,eq⟩,yes⟩,no⟩
  have src : Good P d b (w.col (num 0)) w.arg := w.valid
  obtain ⟨e,ok,k⟩ := renamed p src hx hy
  let z : Point c.series (slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,ok⟩
  have sync : comparison.comparison.sync w z := by
    refine ⟨rfl,rfl,?_⟩
    intro i l r pl pr
    by_cases ne : i = x
    · subst i
      exact (readEq x y code w l r pl ((k.2 r).mp pr)).1 eq
    have same := src.unique pl ((k.1 i ne r).mp pr)
    subst r
    exact comparison.self (Trace.ofStep (u := w) (v := w)
      ((Point.frame c.series (slots p d)).refl w)) (src.ok pl)
  exact stable path ⟨⟨z,sync,neg w z rfl rfl k no⟩,yes⟩

#print axioms replacementLine
#print axioms negativeAt
end LTF.TOP3.Command.Env

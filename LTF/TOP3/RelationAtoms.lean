import LTF.TOP3.RelationGraph
import LTF.TOP3.RelativeEquality

/-! Read the atom costs at the four actual labels in two related
assignments. Both labels of the negative atom are taken from the
second assignment at the very same column. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h H l b d r m X v : M}
    {T : Table s t} {L : Series T h H l} {P : Slots T h M}
    {p : Finite P b} {E : Relation P r} {A : Relation P m}

def Conflict (L : Series T h H l) (E : Relation P r) (A : Relation P m) :=
  ∀ {C D x y u z}, Trace L (num 7) C D →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    P.ok (C (num 0)) u → P.ok (C (num 0)) z →
    E.holds (x,u) C → E.holds (y,z) C →
    A.holds (x,y) C → A.deny.holds (u,z) C → False

structure AtomicComparison (L : Series T h H l) (E : Relation P r) : Prop where
  level : le r H
  read : ∃ B : M → M → M → M → Prop, Definable₄ B ∧
    ∀ {i j x y}, Active L P r i j x → Active L P r i j y →
      (B i j x y ↔ E.holds (x,y) (image T j (L.col i)))
  self : ∀ {C x}, Trace L (num 0) C C → P.ok (C (num 0)) x → E.holds (x,x) C
  symm : ∀ {C x y}, Trace L (num 0) C C → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    E.holds (x,y) C → E.holds (y,x) C
  equal : Conflict L E E

def ReadsPair (p : Finite P b) (Sg : M → Sign (Point.frame L (slots p d)))
    (k : Nat) (A : Relation P m) :=
  ∀ i j, lt (LTF.H.pack k [i,j]) d → ∀ (w : Point L (slots p d)) x y,
    At d b w.arg i x → At d b w.arg j y →
      ((Sg (LTF.H.pack k [i,j])).pos w → A.holds (x,y) w.col) ∧
      ((Sg (LTF.H.pack k [i,j])).neg w → A.deny.holds (x,y) w.col)

namespace AtomicComparison

def comparison (a : AtomicComparison L E) : Comparison L P where
  holds C x y := E.holds (x,y) C
  read := by
    obtain ⟨B,db,g⟩ := a.read
    exact ⟨B,db,fun x y => g (x.cut (le_refl _) a.level) (y.cut (le_refl _) a.level)⟩
  self f g := a.self f g
  symm f g k t := a.symm f g k t
  along := by
    intro C D x y f g k u
    exact E.along (x := (x,y)) a.level f ⟨g,k⟩ u
  push := by
    intro C x y j f g k q m t
    exact E.move (x := (x,y)) (f.cut a.level) ⟨g,k⟩ q ((f.map m).bound a.level) t

theorem atomic (a : AtomicComparison L E)
    {Sg : M → Sign (Point.frame L (slots p d))} {k : Nat}
    (read : ReadsPair p Sg k A) (no : Conflict L E A)
    (i j : M) (low : lt (LTF.H.pack k [i,j]) d) :
    (a.comparison.paired p d).Bound (num 7) (Sg (LTF.H.pack k [i,j])) := by
  rintro w t step ⟨⟨u,sync,bad⟩,good⟩
  change a.comparison.sync w u at sync
  have fw : Good P d b (w.col (num 0)) w.arg := w.valid
  have fu : Good P d b (w.col (num 0)) u.arg := by rw [sync.2.1]; exact u.valid
  have li : lt i d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) low
  have lj : lt j d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))
    (snd_lt_pair ..)) low
  obtain ⟨x,g⟩ := fw.get li
  obtain ⟨y,f⟩ := fw.get lj
  obtain ⟨x',g'⟩ := fu.get li
  obtain ⟨y',f'⟩ := fu.get lj
  have missing := (read i j low u x' y' g' f').2 bad
  rw [← sync.2.1] at missing
  exact no (Trace.ofStep (L := L) (u := w) (v := t) step) (fw.ok g) (fw.ok f)
    (fu.ok g') (fu.ok f') (sync.2.2 i x x' g g') (sync.2.2 j y y' f f')
    ((read i j low w x y g f).1 good) missing

theorem formula {c : Chain T h H l X} (a : AtomicComparison c.series E)
    {Sg : M → Sign (Point.frame c.series (slots p d))}
    (q : Comparison.Traceable c.series p d v Sg)
    (f : Logic d (Test.top (Point.frame c.series (slots p d))) Sg (edit p d).under)
    (readEq : ReadsPair p Sg 0 E) (readMem : ReadsPair p Sg 1 A)
    (mem : Conflict c.series E A) (z : M) :
    lt z d → WF z → (a.comparison.paired p d).Bound z (Sg z) :=
  a.comparison.onTrial q f (a.atomic readEq a.equal) (a.atomic readMem mem) z

#print axioms formula
end AtomicComparison
end LTF.TOP3.Command.Env

import LTF.DESCENT.TrialDiagram
import LTF.DESCENT.TrialLogic
import LTF.TOP3.FullSelected

/-! All atomic observations use the same argument of the final
point. The label is read only at an index below the actual width. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.TOP2.Branch (Late Read Traced)
open LTF.TOP3.Command LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l u : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w o last : Assign c g p d}

abbrev Scored (c : Chain T h H l X) (g : Graded P raw rank s) (p : Env.Finite P b)
    (v : M) (hi : lt d H) (k n u : M) (w o last : Assign c g p d) :=
  Score (L := c.series) (p := finite g p) ((alphabet c g p).table d) v hi k n u w o last

noncomputable def label (o : Assign c g p d) (x : M) : M := open Classical in
  if h : lt x d then Classical.choose (Env.Good.get o.valid h) else num 0

theorem labelAt (o : Assign c g p d) (h : lt x d) : Env.At d b o.arg x (label o x) := by
  rw [label,dif_pos h]
  exact Classical.choose_spec (Env.Good.get o.valid h)

theorem readsLabel (o : Assign c g p d) (lo : lt i d) (fit : Fits e d)
    (look : Lookup e i x) : Env.At d b (atEnv e o).arg i (label o x) :=
  (readsAt o lo fit look).mpr (labelAt o (fit i x look))

theorem slotZero (x y : M) : Lookup (pair x (pair y (num 0))) (num 0) x :=
  LTF.H6.Assignment.first _ _

theorem slotOne (x y : M) : Lookup (pair x (pair y (num 0))) (num 1) y := by
  rw [numeral 0,LTF.H6.Assignment.tail]
  exact LTF.H6.Assignment.first _ _

variable (sc : Scored c g p v hi k n u w o last)
include sc

theorem eqLabel (lo : lt (pair (equal i j) e) k) (a : Lookup e i x) (b₁ : Lookup e j y) :
    bit u (pair (equal i j) e) ↔ Full p raw (o.col (num 0)) (label o x) (label o y) := by
  have h := lowCode lo sc.room
  have fit := fitHere lo sc.room
  exact (sc.pos lo).trans (fullEq (w := atEnv e o) sc.good hi h
    (readsLabel o (Names.lhs (j := 0) j h) fit a) (readsLabel o (Names.rhs (j := 0) i h) fit b₁))

theorem memLabel (lo : lt (pair (member i j) e) k) (a : Lookup e i x) (b₁ : Lookup e j y) :
    bit u (pair (member i j) e) ↔ presentIn p raw (o.col (num 0)) (label o x) (label o y) := by
  have h := lowCode lo sc.room
  have fit := fitHere lo sc.room
  exact (sc.pos lo).trans (fullMem (w := atEnv e o) sc.good hi h
    (readsLabel o (Names.lhs (j := 1) j h) fit a) (readsLabel o (Names.rhs (j := 1) i h) fit b₁)).1

theorem eqAddress (l : lt (address 0 x y) k) :
    E (bit u) x y ↔ Full p raw (o.col (num 0)) (label o x) (label o y) :=
  eqLabel sc l (slotZero x y) (slotOne x y)

theorem memAddress (l : lt (address 1 x y) k) :
    R (bit u) x y ↔ presentIn p raw (o.col (num 0)) (label o x) (label o y) :=
  memLabel sc l (slotZero x y) (slotOne x y)

theorem validLabels {tag : Nat} (l : lt (address tag x y) k) :
    P.ok (o.col (num 0)) (label o x) ∧ P.ok (o.col (num 0)) (label o y) := by
  have low : lt (pair (LTF.H6.Diagonal.atom tag (num 0) (num 1)) (pair x (pair y (num 0)))) k := l
  have fit := fitHere low sc.room
  exact ⟨oldOk g (Env.Good.ok o.valid (labelAt o (fit _ _ (slotZero x y)))),
    oldOk g (Env.Good.ok o.valid (labelAt o (fit _ _ (slotOne x y))))⟩

theorem diagram : Diagram k (bit u) := by
  refine ⟨sc.logical,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j e x y a b f l
    exact (eqLabel sc f a b).trans (eqAddress sc l).symm
  · intro i j e x y a b f l
    exact (memLabel sc f a b).trans (memAddress sc l).symm
  · intro x l
    exact (eqAddress sc l).mpr (fullSelf g p (validLabels sc l).1)
  · intro x y l m h
    exact (eqAddress sc m).mpr (Full.rev g ((eqAddress sc l).mp h))
  · intro x y z l m n h r
    exact (eqAddress sc n).mpr (Full.chain g ((eqAddress sc l).mp h) ((eqAddress sc m).mp r))
  · intro x y z l m n h r
    exact (memAddress sc n).mpr (presentCongr g o.front.base ((eqAddress sc l).mp h)
      (fullSelf g p (validLabels sc m).2) ((memAddress sc m).mp r))
  intro x y z l m n h r
  exact (memAddress sc n).mpr (presentCongr g o.front.base
    (fullSelf g p (validLabels sc m).1) ((eqAddress sc l).mp h) ((memAddress sc m).mp r))

#print axioms diagram
end LTF.DESCENT.Trial

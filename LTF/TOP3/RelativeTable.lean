import LTF.TOP3.RelativeLoad

/-! Build the table of both signs through the original proof length
using exactly the original formula depth. No extra trial rows or
coordinates are needed for the new membership predicate. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Down lowEq lowMem eqRead memRead)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {raw : M → M → M → Prop}

namespace Binary

def table (L : Series T h H l) (P : Slots T h M) (raw : M → M → M → Prop)
    (d b c z : M) :=
  entry d b 0 (eqRead L P raw) c z ∨ entry d b 1 (memRead L P raw) c z

theorem eqTable : table L P raw d b (equal x y) (addr i j a) ↔
    ∃ u v, At d b a x u ∧ At d b a y v ∧ eqRead L P raw i j u v := by
  refine ⟨fun t => ?_,fun t => .inl (hit.mpr t)⟩
  exact Or.elim t hit.mp (fun g => (miss (k := 1) (q := 0) (by decide) g).elim)

theorem memTable : table L P raw d b (LTF.H.pack 1 [x,y]) (addr i j a) ↔
    ∃ u v, At d b a x u ∧ At d b a y v ∧ memRead L P raw i j u v := by
  refine ⟨fun t => ?_,fun t => .inr (hit.mpr t)⟩
  exact Or.elim t (fun g => (miss (k := 0) (q := 1) (by decide) g).elim) hit.mp

variable (R : Rows P raw) (down : Down P raw)

theorem tableDef (c : Chain T h H l X) (p : Finite P b) (R : Rows P raw) (d : M) :
    Definable₂ (table c.series P raw d b) :=
  dp_or (entryDef (Relative.eqReadDef c p R) d b 0)
    (entryDef (Relative.memReadDef c p R) d b 1)

theorem eqDisplay : Displays L (lowEq R down) (eqRead L P raw) :=
  fun w => Relative.equalHere R down w

theorem memDisplay : Displays L (lowMem R down) (memRead L P raw) :=
  fun w => Relative.memberHere R down w

include R down in
theorem tableClosed (p : Finite P b) (d : M) (hi : le (S (num 0)) H) :
    Atoms L (slots p d) (table L P raw d b) d := by
  intro c _ _ z w reach h
  exact Or.imp
    (closed p d c 0 (eqDisplay R down) hi z w reach)
    (closed p d c 1 (memDisplay R down) hi z w reach) h

include R down in
theorem tableSelf (p : Finite P b) (d : M) (hi : le (S (num 0)) H) :
    ReflexiveAt L (slots p d) (table L P raw d b) d := by
  intro x h i j a t
  rw [numeral 0] at t
  have low : lt x d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h
  have ok : Good P d b (T.action j (L.col i (num 0))) a := t.2.2.2
  obtain ⟨z,m⟩ := ok.get low
  exact eqTable.mpr ⟨z,z,m,m,(Relative.equalHere R down t.2.1).mpr
    (Relative.lowRefl R down (t.front hi) (ok.ok m))⟩

theorem build (c : Chain T h H l X) (p : Finite P b)
    (R : Rows P raw) (down : Down P raw) (hi : le (S (num 0)) H) (hd : lt d H) :
    ∃ v, Command.Good c.series (edit p d) (table c.series P raw d b) v d ∧
      Logic d (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (edit p d).under :=
  existsLogic c (liftFinite p d) (editDef p d) hd (tableDef c p R d)
    (tableClosed R down p d hi) (tableSelf R down p d hi)

private theorem leaf {k : Nat} (h : k < 2) (x y : M) :
    ¬ Height.Nonleaf (LTF.H.pack k [x,y]) := by
  rintro (⟨_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩)
  · have e : k = 2 := num_inj.mp (pair_inj g).1
    omega
  · have e : k = 3 := num_inj.mp (pair_inj g).1
    omega
  · have e : k = 4 := num_inj.mp (pair_inj g).1
    omega

theorem lookup (g : Command.Good L (edit p d) (table L P raw d b) v d) :
    ByValue L p d v := by
  constructor
  · intro i j
    refine ⟨eqRead L P raw i j,?_⟩
    intro x y z hc f
    exact (g.atLeaf hc (leaf (k := 0) (by decide) x y) f).trans eqTable
  intro i j
  refine ⟨memRead L P raw i j,?_⟩
  intro x y z hc f
  exact (g.atLeaf hc (leaf (k := 1) (by decide) x y) f).trans memTable

variable (g : Command.Good L (edit p d) (table L P raw d b) v d)
include g

theorem eqRep (R : Rows P raw) (down : Down P raw) (h : lt (equal x y) d) :
    Rep L (query p d x y (lowEq R down)) (Pos v (equal x y)) := by
  intro i j z f
  have t : Active L (slots p d) (depth (equal x y)) i j z := by
    rw [depthEq,numeral 0]; exact f
  exact (g.atLeaf h (leaf (k := 0) (by decide) x y) t).trans
    (eqTable.trans (hit.symm.trans (rep p d x y 0 (eqDisplay R down) f)))

theorem memRep (R : Rows P raw) (down : Down P raw) (h : lt (LTF.H.pack 1 [x,y]) d) :
    Rep L (query p d x y (lowMem R down)) (Pos v (LTF.H.pack 1 [x,y])) := by
  intro i j z f
  have t : Active L (slots p d) (depth (LTF.H.pack 1 [x,y])) i j z := by
    rw [depthMem,numeral 0]; exact f
  exact (g.atLeaf h (leaf (k := 1) (by decide) x y) t).trans
    (memTable.trans (hit.symm.trans (rep p d x y 1 (memDisplay R down) f)))

#print axioms build
#print axioms lookup
#print axioms eqRep
#print axioms memRep
end Binary
end LTF.TOP3.Command.Env

import LTF.TOP3.RelativeSigns
import LTF.TOP3.OrbitUnfold

/-! A pair of active rank-one relations described on the same columns,
including simultaneous compatibility in both input positions. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

def Congruent (E A : Relation P (S (num 0))) :=
  ∀ {C x y u z}, Front s h (S (num 0)) C →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    P.ok (C (num 0)) u → P.ok (C (num 0)) z →
    E.holds (x,u) C → E.holds (y,z) C → A.holds (x,y) C → A.holds (u,z) C

structure Alphabet (L : Series T h H l) (p : Finite P b)
    (E A : Relation P (S (num 0))) where
  eq : M → M → M → M → Prop
  mem : M → M → M → M → Prop
  eqDef : Definable₄ eq
  memDef : Definable₄ mem
  eqDisplay : Displays L E eq
  memDisplay : Displays L A mem
  self : ∀ {C x}, Front s h (S (num 0)) C →
    P.ok (C (num 0)) x → E.holds (x,x) C
  symm : ∀ {C x y}, Front s h (S (num 0)) C → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    E.holds (x,y) C → E.holds (y,x) C
  eqCongr : Congruent E E
  memCongr : Congruent E A

namespace Alphabet
variable (α : Alphabet L p E A)

def table (d c z : M) :=
  entry d b 0 α.eq c z ∨ entry d b 1 α.mem c z

theorem eqTable : α.table d (equal x y) (addr i j a) ↔
    ∃ u v, At d b a x u ∧ At d b a y v ∧ α.eq i j u v := by
  refine ⟨fun t => ?_,fun t => .inl (hit.mpr t)⟩
  exact Or.elim t hit.mp (fun g => (miss (k := 1) (q := 0) (by decide) g).elim)

theorem memTable : α.table d (LTF.H.pack 1 [x,y]) (addr i j a) ↔
    ∃ u v, At d b a x u ∧ At d b a y v ∧ α.mem i j u v := by
  refine ⟨fun t => ?_,fun t => .inr (hit.mpr t)⟩
  exact Or.elim t (fun g => (miss (k := 0) (q := 1) (by decide) g).elim) hit.mp

theorem tableDef (d : M) : Definable₂ (α.table d) :=
  dp_or (entryDef α.eqDef d b 0) (entryDef α.memDef d b 1)

theorem tableClosed (d : M) (hi : le (S (num 0)) H) :
    Atoms L (slots p d) (α.table d) d := by
  intro c _ _ z w reach h
  exact Or.imp
    (closed p d c 0 α.eqDisplay hi z w reach)
    (closed p d c 1 α.memDisplay hi z w reach) h

theorem tableSelf (d : M) (hi : le (S (num 0)) H) :
    ReflexiveAt L (slots p d) (α.table d) d := by
  intro x h i j a t
  rw [numeral 0] at t
  have low : lt x d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h
  have ok : Good P d b (T.action j (L.col i (num 0))) a := t.2.2.2
  obtain ⟨z,m⟩ := ok.get low
  exact α.eqTable.mpr ⟨z,z,m,m,(α.eqDisplay t.2.1).mpr (α.self (t.front hi) (ok.ok m))⟩

end Alphabet

theorem build (c : Chain T h H l X) (α : Alphabet c.series p E A)
    (hi : le (S (num 0)) H) (hd : lt d H) :
    ∃ v, Command.Good c.series (edit p d) (α.table d) v d ∧
      Logic d (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (edit p d).under :=
  existsLogic c (liftFinite p d) (editDef p d) hd (α.tableDef d)
    (α.tableClosed d hi) (α.tableSelf d hi)

theorem leaf {k : Nat} (h : k < 2) (x y : M) :
    ¬ Height.Nonleaf (LTF.H.pack k [x,y]) := by
  rintro (⟨_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩)
  · have e : k = 2 := num_inj.mp (pair_inj g).1
    omega
  · have e : k = 3 := num_inj.mp (pair_inj g).1
    omega
  · have e : k = 4 := num_inj.mp (pair_inj g).1
    omega


variable {α : Alphabet L p E A}

theorem lookup (g : Command.Good L (edit p d) (α.table d) v d) :
    ByValue L p d v := by
  constructor
  · intro i j
    refine ⟨α.eq i j,?_⟩
    intro x y z hc f
    exact (g.atLeaf hc (leaf (k := 0) (by decide) x y) f).trans α.eqTable
  intro i j
  refine ⟨α.mem i j,?_⟩
  intro x y z hc f
  exact (g.atLeaf hc (leaf (k := 1) (by decide) x y) f).trans α.memTable

#print axioms build
#print axioms lookup
end LTF.TOP3.Command.Env.Square

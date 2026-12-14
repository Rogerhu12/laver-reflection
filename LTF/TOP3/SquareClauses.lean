import LTF.TOP3.SquarePreserve

/-! All five syntactic cases respect pointwise synchronization.
The binder case uses one common update on the two assignments. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

variable {α : Alphabet L p E A}

variable (g : Command.Good L (edit p d) (α.table d) v d)
  (hd : lt d H)
include g hd

theorem fixedEq (h : lt (equal x y) d) : Fixed α d v (equal x y) := by
  intro i j e z a b m
  have l := le_of_lt (affordable hd h)
  have f := a.front l
  rw [depthEq,numeral 0] at f
  change Pos v (equal x y) (addr i j e) ↔ Pos v (equal x y) (addr i j z)
  rw [g.atLeaf h (leaf (k := 0) (by decide) x y) a,
    g.atLeaf h (leaf (k := 0) (by decide) x y) b,α.eqTable,α.eqTable]
  have t := m.reverse a.2.1 f a.2.2.2 b.2.2.2
  exact ⟨m.shifted a.2.1 f a.2.2.2 b.2.2.2 α.eqDisplay α.eqCongr,
    t.shifted a.2.1 f b.2.2.2 a.2.2.2 α.eqDisplay α.eqCongr⟩

theorem fixedMem (h : lt (LTF.H.pack 1 [x,y]) d) : Fixed α d v (LTF.H.pack 1 [x,y]) := by
  intro i j e z a b m
  have l := le_of_lt (affordable hd h)
  have f := a.front l
  rw [depthMem,numeral 0] at f
  change Pos v (LTF.H.pack 1 [x,y]) (addr i j e) ↔ Pos v (LTF.H.pack 1 [x,y]) (addr i j z)
  rw [g.atLeaf h (leaf (k := 1) (by decide) x y) a,
    g.atLeaf h (leaf (k := 1) (by decide) x y) b,α.memTable,α.memTable]
  have t := m.reverse a.2.1 f a.2.2.2 b.2.2.2
  exact ⟨m.shifted a.2.1 f a.2.2.2 b.2.2.2 α.memDisplay α.memCongr,
    t.shifted a.2.1 f b.2.2.2 a.2.2.2 α.memDisplay α.memCongr⟩

theorem fixedNeg (h : lt (opposite a) d) (m : Fixed α d v a) :
    Fixed α d v (opposite a) := by
  have n := negative g hd (lt_trans (Height.negSmall _) h) m
  intro i j e z f t k
  change Pos v (opposite a) (addr i j e) ↔ Pos v (opposite a) (addr i j z)
  rw [g.atOpp h f,g.atOpp h t]
  rw [depthNeg] at f t
  exact n _ _ _ _ f t k

theorem fixedImp (h : lt (arrow a u) d) (m : Fixed α d v a) (k : Fixed α d v u) :
    Fixed α d v (arrow a u) := by
  have n := negative g hd (lt_trans (Height.right ..) h) k
  have top := le_of_lt (affordable hd h)
  have left : le (depth a) (depth (arrow a u)) := by
    rw [depthImp]
    exact le_trans (leftRank a u) (le_of_lt (lt_succ_self _))
  have right : le (S (depth u)) (depth (arrow a u)) := by
    rw [depthImp]
    exact le_trans (rightRank a u) (le_of_lt (lt_succ_self _))
  have low := le_trans (Wire.succMono (zero_le _)) right
  unfold Fixed at m ⊢
  unfold NoChange at n
  have p := (m.weaken top left).both (n.weaken top right)
  exact (p.reject low top).via (fun f => g.arrowBy hd h f)

theorem fixedAll (h : lt (quant x a) d) (m : Fixed α d v a) :
    Fixed α d v (quant x a) := by
  have n := negative g hd (lt_trans (Height.sub ..) h) m
  have top := le_of_lt (affordable hd h)
  have r : le (S (depth a)) (depth (quant x a)) := by
    rw [depthAll]
    exact le_of_lt (lt_succ_self _)
  have hx : lt x d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h
  have low := le_trans (Wire.succMono (zero_le _)) r
  unfold Fixed
  unfold NoChange at n
  have p := (n.weaken top r).bind low top hx
  exact (p.reject low top).via (fun f => g.quantBy hd h f)

#print axioms fixedEq
#print axioms fixedImp
#print axioms fixedAll
end LTF.TOP3.Command.Env.Square

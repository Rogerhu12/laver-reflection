import LTF.TOP3.SquareSync

/-! Synchronization through the complete common row action of a
rejection, followed by the two possible operations in its scope. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

variable {α : Alphabet L p E A}

variable {U V : M → M → M → Prop}

def Preserves (α : Alphabet L p E A) (d r : M) (U : M → M → M → Prop) :=
  ∀ i j e z, Active L (slots p d) r i j e → Active L (slots p d) r i j z →
    Sync α d i j e z → (U i j e ↔ U i j z)

namespace Preserves

theorem weaken (m : Preserves α d r U) (h : le n H) (k : le r n) :
    Preserves α d n U :=
  fun _ _ _ _ a b => m _ _ _ _ (a.cut h k) (b.cut h k)

theorem both (m : Preserves α d r U) (g : Preserves α d r V) :
    Preserves α d r (fun i j x => U i j x ∧ V i j x) :=
  fun _ _ _ _ a b t => and_congr (m _ _ _ _ a b t) (g _ _ _ _ a b t)

theorem via (m : Preserves α d r U)
    (f : ∀ {i j x}, Active L (slots p d) r i j x → (V i j x ↔ U i j x)) :
    Preserves α d r V :=
  fun _ _ _ _ a b t => (f a).trans ((m _ _ _ _ a b t).trans (f b).symm)

theorem reject (m : Preserves α d r U) (low : le (S (num 0)) r) (high : le r H) :
    Preserves α d r (fun i j x => ByRow L (slots p d) r i j x (U i)) := by
  intro i j e z a b same
  have t {q k : M} (hq : Row T h q) (comp : Compose T q j k)
      (sm : lt (T.action k (L.col i r)) s) :
      U i k ((slots p d).push q e) ↔ U i k ((slots p d).push q z) := by
    rw [comp.action] at sm
    have g := a.front high
    exact m i k _ _ (a.move high hq sm comp) (b.move high hq sm comp)
      (same.act a.2.1 (g.cut low) a.2.2.2 b.2.2.2 hq comp ((g.map sm).bound low))
  exact ⟨fun h q w k c f n => h q w k c f ((t w c f).mpr n),
    fun h q w k c f n => h q w k c f ((t w c f).mp n)⟩

def Counter (L : Series T h H l) (p : Finite P b) (d x : M)
    (U : M → M → M → Prop) (i j e : M) :=
  ∃ y, (slots p d).ok (T.action j (L.col i (num 0))) y ∧
    (edit p d).alter x e y ∧ U i j y

private theorem pass (m : Preserves α d r U)
    (low : le (S (num 0)) r) (high : le r H) (hx : lt x d)
    (a : Active L (slots p d) r i j e) (b : Active L (slots p d) r i j z)
    (h : Sync α d i j e z) (c : Counter L p d x U i j e) :
    Counter L p d x U i j z := by
  obtain ⟨y,u,off,t⟩ := c
  obtain ⟨w,g,v,n⟩ := h.update a.2.1 ((a.front high).cut low) hx u b.2.2.2 off
  exact ⟨w,g,v,(m _ _ _ _ (a.fill u) (b.fill g) n).mp t⟩

theorem bind (m : Preserves α d r U)
    (low : le (S (num 0)) r) (high : le r H) (hx : lt x d) :
    Preserves α d r (Counter L p d x U) := by
  intro i j e z a b h
  exact ⟨m.pass low high hx a b h,
    m.pass low high hx b a (h.reverse a.2.1 ((a.front high).cut low) a.2.2.2 b.2.2.2)⟩

end Preserves

def Fixed (α : Alphabet L p E A) (d v a : M) :=
  Preserves α d (depth a) (fun i j x => Pos v a (addr i j x))

def NoChange (α : Alphabet L p E A) (d v a : M) :=
  Preserves α d (S (depth a)) (fun i j x => Neg v a (addr i j x))

theorem negative (g : Command.Good L (edit p d) (α.table d) v d) (hd : lt d H)
    (h : lt a d) (m : Fixed α d v a) : NoChange α d v a := by
  have b := succ_le_of_lt (affordable hd h)
  unfold Fixed at m
  have k := m.weaken b (le_of_lt (lt_succ_self _))
  unfold NoChange
  exact (k.reject (Wire.succMono (zero_le _)) b).via (fun f => g.negBy hd h f)

#print axioms Preserves.reject
#print axioms Preserves.bind
#print axioms negative
end LTF.TOP3.Command.Env.Square

import LTF.CHOICE.MeanSets
import LTF.TOP2.TableCoding

/-! Interpretation of the fixed scheme directly at its independent
formula code, using the first-unused-name argument of each builder. -/
namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
open Source (closedCode)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {k i j l : T} {x y z : X} {p q : Z} {P Q : Prop}

structure Name (w : World M X) (e : M) (k i : T) (x : X) : Prop where
  saved : Reading.Saved w e (closedCode k) (closedCode i) x

def Real (w : World M X) (e : M) (k : T) (p : Z) (P : Prop) :=
  w.holds (closedCode (p k)) e ↔ P

theorem Name.up (a : Name w e k i x) (v : X) :
    Name w (w.put e (closedCode k) v) (inc k) i x := ⟨a.saved.up v⟩

theorem fresh (w : World M X) (e : M) (k : T) (v : X) :
    Name w (w.put e (closedCode k) v) (inc k) k v := ⟨Reading.Saved.here ..⟩

theorem equalAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (eqZ i j) (x = y) := Reading.eq a.saved b.saved

theorem edgeAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (memZ i j) (w.mem x y) := Reading.mem a.saved b.saved

theorem Real.neg (a : Real w e k p P) :
    Real w e k (notZ p) (¬ P) := (w.negAt (closedCode (p k)) e).trans (not_congr a)

theorem Real.imp (a : Real w e k p P) (b : Real w e k q Q) :
    Real w e k (joinZ impS p q) (P → Q) :=
  (w.impAt (closedCode (p k)) (closedCode (q k)) e).trans (imp_congr a b)

theorem Real.both (a : Real w e k p P) (b : Real w e k q Q) :
    Real w e k (joinZ andS p q) (P ∧ Q) :=
  (w.conjAt (closedCode (p k)) (closedCode (q k)) e).trans (and_congr a b)

theorem Real.alt (a : Real w e k p P) (b : Real w e k q Q) :
    Real w e k (joinZ orS p q) (P ∨ Q) := by
  refine Iff.trans (a.neg.imp b) ?_
  exact ⟨fun h => (Classical.em P).imp id h,fun h n => h.resolve_left n⟩

theorem Real.iff' (a : Real w e k p P) (b : Real w e k q Q) :
    Real w e k (joinZ iffS p q) (P ↔ Q) :=
  (w.equivAt (closedCode (p k)) (closedCode (q k)) e).trans (iff_congr a b)

variable {r : T → Z} {A : X → Prop}

theorem every (a : ∀ v, Real w (w.put e (closedCode k) v) (inc k) (r k) (A v)) :
    Real w e k (allZ r) (∀ v, A v) :=
  (w.allAt (closedCode k) (closedCode (r k (inc k))) e).trans (forall_congr' a)

theorem witness (a : ∀ v, Real w (w.put e (closedCode k) v) (inc k) (r k) (A v)) :
    Real w e k (exZ r) (∃ v, A v) :=
  (w.someAt (closedCode k) (closedCode (r k (inc k))) e).trans (exists_congr a)

theorem eachIn (a : Name w e k i x)
    (d : ∀ v, Real w (w.put e (closedCode k) v) (inc k) (r k) (A v)) :
    Real w e k (onSet i r) (∀ v, w.mem v x → A v) := by
  unfold onSet
  apply every
  exact fun v => (edgeAt (fresh ..) (a.up v)).imp (d v)

theorem someIn (a : Name w e k i x)
    (d : ∀ v, Real w (w.put e (closedCode k) v) (inc k) (r k) (A v)) :
    Real w e k (inSet i r) (∃ v, w.mem v x ∧ A v) := by
  unfold inSet
  apply witness
  exact fun v => (edgeAt (fresh ..) (a.up v)).both (d v)

theorem Real.convert (a : Real w e k p P) (b : P ↔ Q) : Real w e k p Q := Iff.trans a b

theorem empty (a : Name w e k i x) : Real w e k (emptyZ i) (G.EmptyAt w.mem x) :=
  Reading.empty a.saved

theorem nextAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (succZ i j) (G.Next w.mem x y) := Reading.successor a.saved b.saved

theorem op (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (ordered l i j) (G.OP w.mem x y z) := Reading.ordered a.saved b.saved c.saved

theorem atEntry (a : Name w e k i x) (b : Name w e k j y) (c : Name w e k l z) :
    Real w e k (atZ i j l) (G.Reads w.mem x y z) := Reading.entry a.saved b.saved c.saved

theorem natural (a : Name w e k i x) :
    Real w e k (natZ i) (Arithmetic.Natural w.mem x) := Reading.natural a.saved

theorem functionOnAt (a : Name w e k i x) (b : Name w e k j y) :
    Real w e k (functionOn i j) (Arithmetic.FunctionOn w.mem x y) :=
  Reading.function a.saved b.saved

#print axioms functionOnAt
end LTF.CHOICE.Scheme

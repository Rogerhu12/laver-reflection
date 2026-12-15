import LTF.GROWTH.Witness.Deny

/-! Keep the arithmetic names in reverse order on the tuple, while
the set-theoretic variables are filled in increasing order. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}
open LTF.I.Translate.PAInd (Derived matrixRow)
open LTF.I.Translate.Internal (high)
open LTF.DESCENT (World)
variable {L : Kit D.raw} {p e a c : M} {d : Nat}

structure Packet (L : Kit D.raw) (A : D.Arithmetic) (a : M) (d : Nat) (e : M) : Prop where
  names : Names L A a (num d)
  aligned : Layout L.world a (num d) e

theorem Packet.empty (L : Kit D.raw) (A : D.Arithmetic) (e : M) :
    Packet L A (num 0) 0 e := by
  refine ⟨⟨drops_start _,fun _ h => (not_lt_zero _ h).elim⟩,?_⟩
  intro i l _ eq
  rw [add_succ] at eq
  exact (succ_ne_zero _ eq).elim

theorem Packet.extend {A : D.Arithmetic} (h : Packet L A a d e) (digit : L.Digit A i) :
    Packet L A (pair i a) (d+1) (L.world.put e (high (num d)) (L.label i)) := by
  constructor
  · rw [numeral]
    exact h.names.extend digit
  rw [numeral]
  exact layoutExtend _ h.aligned h.names.1

theorem Book.signal (B : Book D G r)
    (h : Packet L B.arith a d e)
    (row : Derived I.Translate.program (matrixRow c (num d) p))
    (yes : L.world.reads p e) : G c a := by
  let W : Bridge L B.arith := ⟨B.laws,L.calculation B.arith⟩
  exact ((W.derive row).2 a h.names e h.aligned).mp yes

theorem openWrapper {X : Type} (w : World M X) (i p e : M) :
    w.reads (I.Translate.Internal.wrap i p) e ↔
      ∃ x, B.ArithGraph.InOmega w.mem x ∧ w.reads p (w.put e (high i) x) :=
  w.readWrapper i p e

def guardAll (i p : M) :=
  I.Translate.Internal.bin 4 (high i)
    (I.Translate.Internal.bin 3 (I.Translate.Internal.natural (high i)) p)

theorem openAll {X : Type} (w : World M X) (i p e : M)
    (h : w.reads (guardAll i p) e) (x : X) (nat : B.ArithGraph.InOmega w.mem x) :
    w.reads p (w.put e (high i) x) := by
  change w.holds (DESCENT.Repair.code (DESCENT.Code.each (high i)
    (DESCENT.Code.arrow (H6.Binders.natGuard (high i)) p))) e at h
  rw [DESCENT.Repair.allOp,DESCENT.Repair.impOp,w.allAt] at h
  apply (w.impAt _ _ _).mp (h x)
  apply (w.readNat i _).mpr
  change B.ArithGraph.InOmega w.mem (w.value (w.put e (high i) x) (high i))
  rwa [w.here]

#print axioms Book.signal
#print axioms openAll
end LTF.GROWTH.Witness

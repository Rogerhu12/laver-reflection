import LTF.D.PairAdvance

/-! A syntactic projection theorem between two arbitrary valid tables.
The small modulus divides the large one. The proof uses no prior
existence or uniqueness theorem for a family of tables. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Step
variable {n : Nat} {Γ : Context n} {t : Tables n} {a b x : Address n}

def allPairs (t : Tables n) := below t.D (row t.lift (var 0))

theorem forRow {A : Term n} (g : Proof Γ (ground t))
    (up : Proof Γ (above t.D A (row t.lift (var 0)))) : Proof Γ (row t A) := by
  let a : Address (n+1) := ⟨var 0,A.lift⟩
  let p := link t.lift a
  have k := shiftProof up
  simp only [above, below, Form.lift, Form.sub, rowSub, tableUp, tableShift, Term.sub,
    upTerm, shiftEq] at k
  exact .gen (.intro (allColumns (a := a) (.pair ((shiftGround g).more p)
    (.pair (.here p _) (k.more p)))))

theorem allRows (g : Proof Γ (ground t)) : Proof Γ (allPairs t) := by
  apply downward t.D (row t.lift (var 0))
  have e : insertAfter (row t.lift (var 0)) = row t.lift.lift (var 0) := by
    simp only [insertAfter, rowSub, tableUp, tableShift, Term.sub] <;> rfl
  unfold descentStep
  rw [e]
  exact .intro (.intro (forRow (A := var 0) (((shiftGround g).more _).more _) (.here _ _)))

theorem projectPair (g : Proof Γ (ground t)) (r : Proof Γ (link t a))
    (s : Proof Γ (link t b)) : Proof Γ (product t a b) := by
  have h := specializeBelow (allRows g) r.snd.fst
  simp only [Form.inst, rowSub, tablePlug, Term.sub] at h
  exact stripeUse (rowUse h r) s

theorem readPair (c : Proof Γ (cells t a b x)) {y Y : Term n}
    (l : Proof Γ (C t.d t.M a.lo b.lo y)) (r : Proof Γ (C t.D t.N a.hi b.hi Y)) :
    Proof Γ (residue t.d Y y) := by
  have lo := ((entryProof t.d t.M a.lo b.lo x.lo y).closed.mp c.snd.fst).mp l
  have hi := ((entryProof t.D t.N a.hi b.hi x.hi Y).closed.mp c.snd.snd).mp r
  exact smallCongr (largeCongr c.fst.snd.snd hi) lo

theorem project (g : Proof Γ (ground t)) (r : Proof Γ (link t a))
    (s : Proof Γ (link t b)) {y Y : Term n}
    (l : Proof Γ (C t.d t.M a.lo b.lo y)) (k : Proof Γ (C t.D t.N a.hi b.hi Y)) :
    Proof Γ (residue t.d Y y) := by
  let p := upper t.lift a.lift b.lift (var 0)
  apply Proof.exE (p := p) (projectPair g r s)
  rw [residueLift]
  let j : Address (n+2) := ⟨var 1,var 0⟩
  let q := cells t.lift.lift a.lift.lift b.lift.lift j
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [residueLift]
  exact readPair (t := t.lift.lift) (a := a.lift.lift) (b := b.lift.lift)
    (x := j) (.here q _) ((raiseEntry ((raiseEntry l).more p)).more q)
    ((raiseEntry ((raiseEntry k).more p)).more q)

def data : Tables 4 := ⟨var 3,var 2,var 1,var 0⟩
def sentence : Form 0 := close (.imp (ground data) (allPairs data))

theorem proof : PA sentence := closeProof (n := 4) (.intro (allRows (Proof.here (ground data) [])))

end LTF.D.Internal.Projection

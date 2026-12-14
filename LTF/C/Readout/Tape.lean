import LTF.U1.Readout

/-! Composition of independently checked ZF tapes. The producer of a tape
need not supply a Hilbert tree, a replay function or a proof of soundness. -/
namespace LTF.C.Hilbert.Readout.Tape
open Formula
open LTF.U1.Arithmetic

abbrev Arrow (p q : Formula) := Checked (imp p q)

variable {p q r : Formula}

def weaken (p : Formula) (d : Checked q) : Arrow p q :=
  step (single (.const q p)) d

def chain (d : Arrow p q) (e : Arrow q r) : Arrow p r :=
  step (step (single (.apply p q r)) (weaken p e)) d

private def pairTree (p q : Formula) : Tree (imp p (imp q (conj p q))) :=
  (Seq.pair (Seq.top.weak : Seq [q,p] p) Seq.top).intro.intro.proof

def pair (d : Checked p) (e : Checked q) : Checked (conj p q) :=
  step (step (compile (pairTree p q)) d) e

def both (d : Arrow p q) (e : Arrow p r) : Arrow p (conj q r) :=
  step (step (single (.apply p r (conj q r))) (chain d (compile (pairTree q r)))) e

def keep (d : Arrow p q) : Arrow p (conj p q) :=
  both (compile (Seq.self (Γ := []) p).proof) d

/-- Generalization must precede the cut. An open tape for p → q cannot
be used as a local assumption while eliminating the witness of p. -/
private def eliminate (v : Nat) (g : q.occurs v = false) (p : Formula) :
    Tree (imp (all v (imp p q)) (imp (ex v p) q)) := by
  have h : Seq [all v (imp p q)] (all v (imp p q)) := Seq.top
  have k := OpenB.hide (Γ := [all v (imp p q)]) (p := p) (q := q) v
    ⟨h.spec.proof⟩ (by simp [Fresh,occurs]) g
  exact k.intro.intro.proof

def dropWitness (v : Nat) (g : q.occurs v = false) (d : Arrow p q) : Arrow (ex v p) q :=
  step (compile (eliminate v g p)) (generalize v d)

def lift (v : Nat) (d : Arrow p q) : Arrow (ex v p) (ex v q) :=
  dropWitness (q := ex v q) v (by simp [ex,occurs]) (chain d (compile
    (Seq.witness v (Seq.top : Seq [q] q)).intro.proof))

def hideStages (g : OpenB.UnaryGoal q) (d : Arrow p q) :
    (n : Nat) → Arrow (Stage.bind p n) q
  | 0 => d
  | n+1 => dropWitness (n+1) (g _ (Nat.succ_ne_zero n)) (hideStages g d n)

/-- The first two slots are d and p, followed by the level and the threshold.
The table code belongs to the second tape. -/
def lengths := ex 70 (ex 71 (ex 1 (ex 72 sized)))
abbrev Period := Arrow orbit lengths
abbrev Digits := Arrow sized (ex 2 Witness.witnesses)

def join (a : Period) (b : Digits) : Arrow orbit goal :=
  let t := chain b (dropWitness 2 (unary 2 (by decide)) (compile Witness.introduce))
  let i := dropWitness 72 (unary 72 (by decide)) t
  let j := dropWitness 1 (unary 1 (by decide)) i
  let k := dropWitness 71 (unary 71 (by decide)) j
  chain a (dropWitness 70 (unary 70 (by decide)) k)

def finish (d : Arrow orbit goal) : Checked Direct.readout :=
  generalize 0 (weaken Statement.inductiveAtZero
    (chain Bundle.tape (hideStages unary (chain (compile start) d) 58)))

def readout (a : Period) (b : Digits) : Checked Direct.readout := finish (join a b)

/-- Recover the open implication from *any* finished tape. The natural
number guard comes from the original data of this orbit. -/
private def openTree : Tree (imp Direct.readout (imp orbit goal)) := by
  have h : Seq [orbit,Direct.readout] orbit := Seq.top
  have r : Seq [orbit,Direct.readout] Direct.readout := Seq.top.weak
  have d := h.first.first
  have e := (Seq.mp.liftTree (LTF.U1.introduceBind Reduction.data 58)).mp d
  have f := (Seq.mp.liftTree Direct.enrich).mp e
  exact ((r.spec.mp d.first).mp f).intro.intro.proof

def recover (d : Checked Direct.readout) : Arrow orbit goal :=
  step (compile openTree) d

theorem exactCut : Nonempty (Checked Direct.readout) ↔ Nonempty (Arrow orbit goal) :=
  ⟨fun ⟨d⟩ => ⟨recover d⟩, fun ⟨d⟩ => ⟨finish d⟩⟩

theorem verified (a : Period) (b : Digits) :
    B.Prf .zf (B.tapeCode (readout a b).val) (toB Direct.readout).code = true := by
  rw [B.Prf_code]
  exact (readout a b).property

#check join
#check readout
#print axioms exactCut
#print axioms verified

end LTF.C.Hilbert.Readout.Tape

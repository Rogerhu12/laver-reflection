import LTF.LA2.Catalogue
import LTF.LA2.Row5
import LTF.LA2.Diagonal

/-! Common PA conclusions of all three lanes of B.prfAt. In particular
the equality rules can only come from actual logical checks. -/
namespace LTF.LA2.Scan
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Internal (nodeT pairT)
open LTF.I.Lines (active valid)
open LTF.Endpoint (r)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

private theorem lowTag {k : Nat} {xs : List M} {i b : M} (hk : k < 5)
    (e : H.pack k xs = pair i b) : lt i (num 5) := by
  have eq : num k = i := (pair_inj e).1
  rw [← eq]
  exact num_lt.mpr hk

private theorem builtLow {o q : M} (h : Catalogue.Built o q) {i b : M}
    (e : o = pair i b) : lt i (num 5) := by
  cases h <;> refine lowTag ?_ e <;> decide

theorem equalityCheck (ρ : Fin 8 → M) (c p i b : M)
    (hi : lt i (num 7)) (lo : ¬ lt i (num 5))
    (e : ρ 1 = row c (one 0 (pair i b)) p)
    (pr : sat ρ (B.prfAt (.var 1) (.var 0))) :
    ρ 0 = c ∧ Runs B.Raw.logical (pair (pair i b) (ρ 0)) (num 1) := by
  obtain ⟨eq,yes|made⟩ := Catalogue.source ρ pr c p i b hi e
  · exact ⟨eq,yes⟩
  · exact (lo (builtLow made (i := i) (b := b) rfl)).elim

def proofAt : Form 8 := B.prfAt (.var 1) (.var 0)

def equalityHead : Form 8 :=
  .ex (.ex (.and (.lt (.var 1) (.num 7))
    (.and (.neg (.lt (.var 1) (.num 5)))
      (I.Instruction.starts (.var 3) (nodeT 0 [pairT (.var 1) (.var 0)])))))

/-- Both equality axioms, including replacement in an internal formula.
The original graph of the safety and substitution tests is retained. -/
theorem equalityTrace : Proof [proofAt,equalityHead] recognised := by
  apply I.consequence
  intro N ops pa ρ g
  have head : sat ρ equalityHead := g _ (.tail _ (.head _))
  simp only [equalityHead,I.Instruction.starts,sat_ex,sat_and,sat] at head
  obtain ⟨i,b,hi,lo,q,p,e⟩ := head
  obtain ⟨eq,yes⟩ := equalityCheck ρ q p i b hi lo e (g _ (.head _))
  rw [recognised,sat_ex]
  refine ⟨pair i b,(sat_and ..).mpr ⟨?_,(satGraph ..).mpr yes⟩⟩
  rw [origin,sat_ex]
  exact ⟨p,show ρ 1 = row (ρ 0) (one 0 (pair i b)) p from eq.symm ▸ e⟩

/-- Every checked logical conclusion is the one on the very first row. -/
theorem sameClaim : Proof [proofAt,logicalHead] (.ex origin) := by
  apply I.consequence
  intro N ops pa ρ g
  have head : sat ρ logicalHead := g _ (.tail _ (.head _))
  simp only [logicalHead,I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat] at head
  obtain ⟨i,b,hi,q,p,e⟩ := head
  have eq := (Catalogue.source ρ (g _ (.head _)) q p i b hi e).1
  rw [sat_ex]
  refine ⟨pair i b,?_⟩
  rw [origin,sat_ex]
  exact ⟨p,show ρ 1 = row (ρ 0) (one 0 (pair i b)) p from eq.symm ▸ e⟩

theorem diagonalClaim (ρ : Fin 7 → M) (q p i c : M)
    (ht : ρ 0 = row q (one 0 (one 5 i)) p)
    (hc : sat (ext c ρ) proofAt) : c = diag i := by
  have lo : ¬ lt (num 5 : M) (num 5) := fun h => Nat.lt_irrefl 5 (num_lt.mp h)
  have h := equalityCheck (ext c ρ) q p (num 5) (pair i (num 0)) (small (by decide)) lo ht hc
  exact diagonalOf (Checker.splitLogical h.2) i rfl

theorem extractAll : Proof [active,tag5] hasReflexive := by
  apply I.consequence
  intro N ops pa ρ g
  obtain ⟨i,q,p,ht⟩ := tagAt ρ (g _ (.tail _ (.head _)))
  have act : sat ρ active := g _ (.head _)
  obtain ⟨c,hc⟩ := (sat_ex ρ proofAt).mp ((sat_and ..).mp act).2
  exact moveClaim ρ c i (diagonalClaim ρ q p i c ht hc) hc

/-- A replacement reading can discharge precisely the reflexivity
case by proving its object-language diagonal uniformly in the name. -/
theorem readDiagonal (t : Form 7) (hd : Proof [] (diagonalAt t)) :
    Proof [tag5] (valid t) := by
  apply I.consequence
  intro N ops pa ρ g
  obtain ⟨i,q,p,ht⟩ := tagAt ρ (g _ (.head _))
  intro _ c hc
  have eq := diagonalClaim ρ q p i c ht hc
  let σ := fun j : Fin 6 => ρ j.succ
  have he : ρ = ext (ρ 0) σ := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  have h := sound hd (ext i σ)
  rw [diagonalAt,sat_inst] at h
  rw [he,eq]
  exact (I.sat_skip σ (ρ 0) (diag i) t).mpr ((I.sat_skip σ i (diag i) t).mp h)

/-- The actual H5 reading gives the opposite answer, independent of
which lane supplied the checked conclusion. -/
theorem invalidAll : Proof [active,tag5] (.neg (valid r.truth)) := by
  apply Proof.negI (q := hasReflexive)
  · exact extractAll.more _
  · have v := Proof.here (valid r.truth) [active,tag5]
    exact ((incompatible.weak (by intro _ h; cases h)).mp v).mp ((Proof.here active [tag5]).more _).fst

private theorem headAt (t : Form 7) :
    Proof [active,tag5] (I.Lines.table t).logic := by
  apply I.consequence
  intro N ops pa ρ g
  obtain ⟨i,q,p,ht⟩ := tagAt ρ (g _ (.tail _ (.head _)))
  change sat ρ (.and active (I.Instruction.logical (.var 0)))
  rw [sat_and]
  refine ⟨g _ (.head _),?_⟩
  simp only [I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat]
  exact ⟨num 5,pair i (num 0),small (i := 5) (by decide),q,p,ht⟩

/-- PA reads the very same line both ways, without constructing a
new proof or changing the ambient assignment, trial, block or index. -/
theorem counterAt :
    Proof [active,tag5] (.and (I.Lines.table r.truth).logic (.neg (valid r.truth))) :=
  .pair (headAt r.truth) invalidAll

#print axioms counterAt
#print axioms sameClaim
#print axioms equalityTrace
#print axioms readDiagonal
#print axioms invalidAll
end LTF.LA2.Scan

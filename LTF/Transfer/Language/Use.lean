import LTF.Transfer.Language.Witness

/-! A closed PA use statement for a matrix with an arbitrary parameter
list. Quantifying s, q and r adds three slots to the p, a environment.
The permutation below recovers the original five-slot layout. -/
namespace LTF.Transfer.Language
open LTF.A.Model hiding slot
open Laver.Arith (Form PA)
open LaverReflection (T F slot N)
open LTF.GROWTH
variable {M : Type} [Ops M] {s q p a r : M}

abbrev Binding := T → T → T → T → F

def row (b : Binding) : Form 5 :=
  .and (b (slot 0) (slot 2) (slot 3) (slot 4) 5)
    (atPair graphPair (slot 0) (slot 1) 5)

def layout : Laver.Arith.Sub 5 5 :=
  Fin.cases (.var 0) (Fin.cases (.var 3) (Fin.cases (.var 4)
    (Fin.cases (.var 1) (fun _ => .var 2))))

def usable (b : Binding) : Form 2 := .ex (.ex (.ex ((row b).sub layout)))

theorem layout_eq (s q p a r : M) :
    (fun i => val (ext r (ext q (ext s (ext a (ext p Fin.elim0))))) (layout i)) =
      env s q p a r := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun l =>
    Fin.cases ?_ (fun m => Fin.cases ?_ (fun z => Fin.elim0 z) m) l) k) j) i <;> rfl

theorem usable_iff (b : Binding) (p a : M) :
    sat (ext a (ext p Fin.elim0)) (usable b) ↔
      ∃ s q r, Sequence.E (env s q p a r) (b (slot 0) (slot 2) (slot 3) (slot 4)) ∧
        Graph s q := by
  unfold usable
  simp only [sat_ex,sat_sub,layout_eq]
  apply exists_congr
  intro s
  apply exists_congr
  intro q
  apply exists_congr
  intro r
  rw [row,sat_and,atPair_iff]
  rfl

variable [IsPA M]

theorem usableTwo {l : M} (ha : Drops a l (num 0)) (hp : Formed (pair (num 2) p) l) :
    sat (ext a (ext p Fin.elim0)) (usable binds) := by
  obtain ⟨r,q,_,_,c,_,g,_⟩ := two ha hp
  exact (usable_iff binds p a).mpr ⟨sentenceCode r,q,r,c,g⟩

theorem usableThree {l : M} (ha : Drops a l (num 0)) (hp : Formed (pair (num 3) p) l) :
    sat (ext a (ext p Fin.elim0)) (usable bindsThree) := by
  obtain ⟨r,q,_,_,c,_,g,_⟩ := three ha hp
  exact (usable_iff bindsThree p a).mpr ⟨doubleCode r,q,r,c,g⟩

def accepts (d : Nat) : Form 3 :=
  .and (A.dropG (.var 1) (.var 2) .zero).toFm.out
    (A.Outer.formed (LaverReflection.cons (N d) (slot 2) 3) (.var 2))

def allMatrices (d : Nat) (b : Binding) : Form 0 :=
  .all (.all (.all (.imp (accepts d) (atPair (usable b) (slot 2) (slot 1) 3))))

theorem accepts_iff (d : Nat) (p a l : M) :
    sat (ext p (ext a (ext l Fin.elim0))) (accepts d) ↔
      Drops a l (num 0) ∧ Formed (pair (num d) p) l := by
  unfold accepts
  rw [sat_and,sat_formed]
  exact and_congr (bv_drop _ _ _ _) Iff.rfl

theorem allMatrices_iff (d : Nat) (b : Binding) :
    sat (M := M) Fin.elim0 (allMatrices d b) ↔ ∀ l a p : M,
      Drops a l (num 0) ∧ Formed (pair (num d) p) l →
        sat (ext a (ext p Fin.elim0)) (usable b) := by
  unfold allMatrices
  simp only [sat,accepts_iff,atPair_iff]
  rfl

theorem allTwo : PA (allMatrices 2 binds) := by
  apply completeness
  intro M ops pa
  exact (allMatrices_iff ..).mpr fun _ _ _ h => usableTwo h.1 h.2

theorem allThree : PA (allMatrices 3 bindsThree) := by
  apply completeness
  intro M ops pa
  exact (allMatrices_iff ..).mpr fun _ _ _ h => usableThree h.1 h.2

def forProgram (p : Nat) (b : Binding) : Form 0 :=
  .all (atPair (usable b) (N p) (LaverReflection.cons (slot 0) (N 0)) 1)

theorem forProgram_iff (p : Nat) (b : Binding) :
    sat (M := M) Fin.elim0 (forProgram p b) ↔
      ∀ e : M, sat (ext (pair e (num 0)) (ext (num p) Fin.elim0)) (usable b) := by
  unfold forProgram
  simp only [sat,atPair_iff]
  rfl

theorem packedPA : PA (forProgram (Record.code Machine.verifier) binds) := by
  apply completeness
  intro M ops pa
  exact (forProgram_iff ..).mpr fun e => usableTwo (programArgs e) programTwo

theorem originalPA : PA (forProgram (Unpacked.code Machine.verifier) bindsThree) := by
  apply completeness
  intro M ops pa
  exact (forProgram_iff ..).mpr fun e => usableThree (programArgs e) programThree

#print axioms allTwo
#print axioms allThree
#print axioms packedPA
#print axioms originalPA
end LTF.Transfer.Language

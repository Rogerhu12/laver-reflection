import LTF.Endpoint.Fixed
import LTF.LA34.Universal
import LTF.LA34.DirectSyntax
import LTF.LA34.FixedSyntax

/-! A local copy of the two closed syntactic interfaces of I4 at
ReferenceContext.mpResult none and genResult none. This branch does
not need the implementation of the reference search. In particular
there is no earlier truth hypothesis in either interface. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model
open LTF.B.Internal (nodeT pairT)
open LTF.I.Lines (active suffix)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace Input
def earlier {n : Nat} (d t p i u c : Term n) : Form n :=
  .and (A.Outer.suffix p i u) (.and (.lt u t)
    (.and (.ex (A.Outer.suffix d.lift (.var 0) u.lift)) (B.prfAt u c)))

def retain (f : Form 8) : Form 7 :=
  .all (.imp (B.prfAt (.var 1) (.var 0))
    (.and suffix.lift (.and (B.prfAt (.var 1) (.var 0)) f)))

def mpRows : Form 14 :=
  .and (.eq (.var 7) (pairT (nodeT 0 [.var 6,nodeT 1 [.var 5,.var 4,.var 3]]) (.var 2)))
    (.and (earlier (.var 11) (.var 7) (.var 2) (.var 5) (.var 1) (nodeT 3 [.var 3,.var 6]))
      (earlier (.var 11) (.var 7) (.var 2) (.var 4) (.var 0) (.var 3)))

def genRows : Form 13 :=
  .and (.eq (.var 6) (pairT (nodeT 0 [.var 5,nodeT 2 [.var 4,.var 3,.var 2]]) (.var 1)))
    (.and (.eq (.var 5) (nodeT 4 [.var 3,.var 2]))
      (earlier (.var 10) (.var 6) (.var 1) (.var 4) (.var 0) (.var 2)))

def mp : Form 7 := .imp (.and active (I.Instruction.mp (.var 0)))
  (retain (.ex (.ex (.ex (.ex (.ex (.ex mpRows)))))))

def gen : Form 7 := .imp (.and active (I.Instruction.gen (.var 0)))
  (retain (.ex (.ex (.ex (.ex (.ex genRows))))))

end Input

variable {M : Type} [Ops M] {n : Nat}

def Checked (t c : M) : Prop := sat (ext t (ext c Fin.elim0)) B.prfTE

def Earlier (d t c : M) : Prop :=
  ∃ u j, Drops d j u ∧ lt u t ∧ Checked u c

variable [IsPA M]

/-- All three lanes give formation for the conclusion actually checked.
In particular this applies to the second reference in mpRows. -/
theorem checkedFormed {t c : M} (h : Checked t c) : Formed c := by
  let ρ := ext t (ext c Fin.elim0)
  change sat ρ (B.prfAt (.var 0) (.var 1)) at h
  rw [B.prfAt,B.HeadCheck.satUnion,B.HeadCheck.satUnion] at h
  rcases h with d|f|s
  · exact directFormedAt ρ (.var 0) (.var 1) d
  · exact fixedFormedAt ρ (.var 0) (.var 1) f
  · exact spliceFormedAt ρ (.var 0) (.var 1) s

theorem Earlier.formed {d t c : M} (h : Earlier d t c) : Formed c := by
  obtain ⟨_,_,_,_,ok⟩ := h
  exact checkedFormed ok

private theorem earlierAt (ρ : Fin n → M) (d t p i u c : Term n)
    (h : sat ρ (Input.earlier d t p i u c)) :
    Earlier (val ρ d) (val ρ t) (val ρ c) := by
  rw [Input.earlier,sat_and,sat_and,sat_and,sat_ex,I.Lines.prf] at h
  obtain ⟨_,small,⟨j,hj⟩,check⟩ := h
  rw [sat_suffix,val_lift,val_lift] at hj
  exact ⟨val ρ u,j,hj,small,check⟩

theorem mpAt (refs : Proof [] Input.mp) (ρ : Fin 6 → M) (t c : M)
    (line : sat (ext t ρ) (.and active (I.Instruction.mp (.var 0))))
    (hc : sat (ext c (ext t ρ)) (B.prfAt (.var 1) (.var 0))) :
    ∃ a, Earlier (ρ 3) t a ∧ Earlier (ρ 3) t (binaryCode 3 a c) := by
  have h := sound refs (ext t ρ)
  rw [Input.mp,sat] at h
  have out := h line
  rw [Input.retain,sat] at out
  have fields := ((sat_and ..).mp ((sat_and ..).mp (out c hc)).2).2
  simp only [sat_ex,Input.mpRows,sat_and] at fields
  obtain ⟨i,j,a,p,u,v,_,arr,ant⟩ := fields
  exact ⟨a,earlierAt _ _ _ _ _ _ _ ant,earlierAt _ _ _ _ _ _ _ arr⟩

theorem genAt (refs : Proof [] Input.gen) (ρ : Fin 6 → M) (t c : M)
    (line : sat (ext t ρ) (.and active (I.Instruction.gen (.var 0))))
    (hc : sat (ext c (ext t ρ)) (B.prfAt (.var 1) (.var 0))) :
    ∃ x a, c = binaryCode 4 x a ∧ Earlier (ρ 3) t a := by
  have h := sound refs (ext t ρ)
  rw [Input.gen,sat] at h
  have out := h line
  rw [Input.retain,sat] at out
  have fields := ((sat_and ..).mp ((sat_and ..).mp (out c hc)).2).2
  simp only [sat_ex,Input.genRows,sat_and] at fields
  obtain ⟨i,x,a,p,u,_,wire,ant⟩ := fields
  exact ⟨x,a,wire,earlierAt _ _ _ _ _ _ _ ant⟩

#print axioms checkedFormed
end LTF.LA34

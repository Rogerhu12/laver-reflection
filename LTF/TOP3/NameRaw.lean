import LTF.TOP3.NameSupport
import LTF.H6.FiniteGraph

/-! Unrestricted rows of a name and their restriction to active members.
The unrestricted rows admit arbitrary arithmetic indices. Only the
restriction is used as a bounded relative family. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem)
variable {M : Type} [Ops M] [IsPA M] {s t h U A x j q k : M}
    {T : Table s t}

def raw (T : Table s t) (h U A j x : M) :=
  Row T h j ∧ lt (T.action j U) s ∧ mem x (push s t j A)

theorem rawDef (T : Table s t) (h U A : M) : Definable₂ (raw T h U A) := by
  have e : raw T h U A = fun j x => Row T h j ∧
      ∃ u a, ActionAt T j U u ∧ lt u s ∧ push s t j A = a ∧ mem x a := by
    funext j x
    apply propext
    exact ⟨fun ⟨r,m,w⟩ => ⟨r,_,_,⟨r.small,rfl⟩,m,rfl,w⟩,
      fun ⟨r,_,_,⟨_,rfl⟩,m,rfl,w⟩ => ⟨r,m,w⟩⟩
  rw [e]
  unfold Definable₂
  apply dp_and (dpRow (T := T) (h := h) (dt_var 0))
  apply dp_ex
  apply dp_ex
  refine dp_and (dpActionAt (T := T) (dt_var 2) (dt_const U) (dt_var 1))
    (dp_and (dp_lt (dt_var 1) (dt_const s)) (dp_and ?_ ?_))
  · exact app₄ (R := fun j x y (_ : M) => push s t j x = y)
      (pushDef s t) (dt_var 2) (dt_const A) (dt_var 0) (dt_var 0)
  · exact app₂ H6.FiniteGraph.memDef (dt_var 3) (dt_var 0)

theorem rawCongr (p : lt (num 0) h) (o : Ok s U A)
    (r : Row T h k) (e : ∀ i, le i U → T.action j i = T.action k i)
    (w : raw T h U A j x) : raw T h U A k x := by
  have eq : push s t j A = push s t k A := (localSlots T p).congr o w.1 r w.2.1 e
  exact ⟨r,by rw [← e U (le_refl _)]; exact w.2.1,by rw [← eq]; exact w.2.2⟩

theorem rawPositive (p : lt (num 0) h) (o : Ok s U A) (w : raw T h U A j x)
    (r : Row T h q) (e : lt (T.action k U) s) (c : Compose T q j k) :
    raw T h U A k ((slots T p).push q x) := by
  have eq : push s t q (push s t j A) = push s t k A := (slots T p).mul o r w.1 c e
  refine ⟨c.row r w.1,e,?_⟩
  rw [← eq]
  rw [c.action] at e
  exact memberImage p (action p o w.1 w.2.1).2 w.2.2 r e

theorem rawFixed (p : lt (num 0) h) (o : Ok s U A) (w : raw T h U A j x)
    (r : Row T (T.action j U) q) : (slots T p).push q x = x :=
  memberFixed (action p o w.1 w.2.1).2 w.2.2 r

theorem rawOmega (p : lt (num 1) h) (b : lt h s) (r : Row T h j)
    (m : lt (T.action j U) s) :
    raw T h U (omega M) j x ↔ ∃ k, x = beta k := by
  rw [raw,omegaPush p b r,memOmega]
  exact ⟨fun f => f.2.2,fun f => ⟨r,m,f⟩⟩

def sectionAt (T : Table s t) (h U A j x : M) :=
  raw T h U A j x ∧ Ok s (T.action j U) x

theorem sectionDef (T : Table s t) (p : lt (num 0) h) (U A : M) :
    Definable₂ (sectionAt T h U A) := by
  have eq : sectionAt T h U A = fun j x => raw T h U A j x ∧
      ∃ u, ActionAt T j U u ∧ Ok s u x := by
    funext j x
    apply propext
    exact ⟨fun ⟨r,w⟩ => ⟨r,_,⟨r.1.small,rfl⟩,w⟩,fun ⟨r,_,⟨_,rfl⟩,w⟩ => ⟨r,w⟩⟩
  rw [eq]
  unfold Definable₂
  apply dp_and (rawDef T h U A)
  apply dp_ex
  exact dp_and (dpActionAt (T := T) (dt_var 1) (dt_const U) (dt_var 0))
    (app₂ (R := Ok s) (okDef T p) (dt_var 0) (dt_var 2))

theorem rawFamily (p : lt (num 0) h) (o : Ok s U A) :
    Relative.Family (slots T p) U (fun j x => raw T h U A j x ∧ Ok s (T.action j U) x) := by
  refine ⟨sectionDef T p U A,fun w => ⟨w.1.1,w.1.2.1,w.2⟩,?_,?_⟩
  · intro j k x _ r e w
    refine ⟨rawCongr p o r e w.1,?_⟩
    rw [← e U (le_refl _)]
    exact w.2
  · intro j q k x r c e w
    refine ⟨rawPositive p o w.1 r e c,?_⟩
    rw [c.action] at e ⊢
    exact (slots T p).valid w.2 r e

#print axioms rawPositive
#print axioms rawFixed
#print axioms rawFamily
end LTF.TOP3.Command.Names

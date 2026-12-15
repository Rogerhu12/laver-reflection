import LTF.B.Recode.Numerals
import LTF.B.Recode.Fixed

/-! Finite-row certificates, interpreted in arbitrary models of PA. -/
namespace LTF.EXPORT.Logical
open Laver.Arith (Form Term)
open LTF.A.Model LTF.B.Recode

variable {M : Type} [Ops M]

def Certificate (r : M) :=
  ∃ B c l, ValidRows Ready B c l ∧ Seen B c l r

def absentRow (a x : M) := A.Model.node 1 a (pair x (num 0))
def replaceRow (a x y b : M) :=
  A.Model.node 2 a (pair x (pair y (pair b (num 0))))

def Formed (a : M) := ∀ h, lt a h → Certificate (well a h)
def Absent (a x : M) := Certificate (absentRow a x)
def Replaced (a x y b : M) := Certificate (replaceRow a x y b)
def Self (a : M) := ∀ x, Replaced a x x a
def Named (x a : M) := Formed a ∧ Self a ∧ ∀ y, y ≠ x → Absent a y

def certificateF : Form 1 :=
  .ex (.ex (.ex (.and
    (rowsF (.var 2) (.var 1) (.var 0))
    (seenF (.var 2) (.var 1) (.var 0) (.var 3)))))

theorem satCertificate (r : M) : holds certificateF r ↔ Certificate r := by
  simp only [holds,certificateF,sat_ex,sat_and,satRowsF,satSeenF,val] <;> rfl

theorem certificateDefinable : Definable (Certificate (M := M)) := by
  have e : Certificate (M := M) = holds certificateF :=
    funext fun r => propext (satCertificate r).symm
  rw [e]
  exact definableHolds _

variable [IsPA M]

theorem Certificate.start {z : M} (step : Ready (fun _ : M => False) z) :
    Certificate z := by
  have empty : ValidRows Ready (num 2 : M) (num 0) (num 0) :=
    fun i hi => False.elim (not_lt_zero i hi)
  have last : Ready (Seen (num 2 : M) (num 0) (num 0)) z :=
    readyMono (fun _ h => False.elim h) step
  obtain ⟨K,t,_,_,dz,valid,_⟩ := appendRow empty last
  exact ⟨K,t,S (num 0),valid,num 0,lt_succ_self _,dz⟩

theorem Certificate.one {r z : M} (h : Certificate r)
    (step : ∀ P : M → Prop, P r → Ready P z) : Certificate z := by
  obtain ⟨B,c,l,rows,seen⟩ := h
  obtain ⟨K,t,_,_,dz,valid,_⟩ := appendRow rows (step _ seen)
  exact ⟨K,t,S l,valid,l,lt_succ_self _,dz⟩

theorem Certificate.two {r s z : M} (h : Certificate r) (g : Certificate s)
    (step : ∀ P : M → Prop, P r → P s → Ready P z) : Certificate z := by
  obtain ⟨B,c,l,rows,hr⟩ := h
  obtain ⟨C,d,n,other,hs⟩ := g
  have last := step (fun x => Seen B c l x ∨ Seen C d n x) (.inl hr) (.inr hs)
  obtain ⟨K,t,_,_,dz,valid,_⟩ := joinRows (R := Ready) readyMono rows other last
  exact ⟨K,t,S (add l n),valid,add l n,lt_succ_self _,dz⟩

theorem build {q : M} (formed : Formed q)
    (step : ∀ (P : M → Prop) h, P (well q h) → Ready P (line q)) :
    Built q := by
  intro m
  let h := S (add m q)
  have mh : lt m h := lt_succ.mpr (le_add_right m q)
  have qh : lt q h := lt_succ.mpr (le_add_left m q)
  obtain ⟨B,c,l,rows,wf⟩ := formed h qh
  obtain ⟨K,t,big,bound,last,valid,keep⟩ := appendRow rows (step _ h wf)
  exact ⟨K,S l,t,big,bound,⟨l,lt_succ_self _,rfl,last⟩,valid,h,mh,keep _ wf⟩

theorem buildWith {q r : M} (formed : Formed q) (extra : Certificate r)
    (step : ∀ (P : M → Prop) h, P (well q h) → P r → Ready P (line q)) :
    Built q := by
  intro m
  let h := S (add m q)
  have mh : lt m h := lt_succ.mpr (le_add_right m q)
  have qh : lt q h := lt_succ.mpr (le_add_left m q)
  obtain ⟨B,c,l,rows,wf⟩ := formed h qh
  obtain ⟨C,d,n,other,hr⟩ := extra
  have last := step (fun x => Seen B c l x ∨ Seen C d n x) h (.inl wf) (.inr hr)
  obtain ⟨K,t,big,bound,dz,valid,keep⟩ :=
    joinRows (R := Ready) readyMono rows other last
  exact ⟨K,S (add l n),t,big,bound,⟨add l n,lt_succ_self _,rfl,dz⟩,
    valid,h,mh,keep _ (.inl wf)⟩

end LTF.EXPORT.Logical

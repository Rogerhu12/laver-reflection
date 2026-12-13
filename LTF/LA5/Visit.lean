import LTF.Endpoint.Fixed

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M]

open LTF.G.UnitPA.Coded (tests parameters visitTest)
open LTF.D.Internal (readF)
open LTF.D.Internal.Supply (radix)

private theorem consTests {n : Nat} (σ : Fin n → M) (a : Form n) (l : List (Form n)) :
    sat σ (tests (a :: l)) ↔ sat σ a ∧ sat σ (tests l) := sat_and σ a (tests l)

variable [IsPA M]

/-- The visit keeps its own witnesses. Only the two column checks
need a syntactic substitution once the field reads are projected. -/
theorem sameVisit (ρ : Fin 11 → M) (t x y : M) :
    sat (ext t (ext x ρ)) visit → sat (ext t (ext y ρ)) visit := by
  intro h
  simp only [visit, hide, sat_ex] at h ⊢
  obtain ⟨s,H,n,b,p,X,o,po,T,c,r,w,A,C,S,h⟩ := h
  refine ⟨s,H,n,b,p,X,o,po,T,c,r,w,A,C,S,?_⟩
  let env (v : M) := ext S (ext C (ext A (ext w (ext r (ext c (ext T (ext po
    (ext o (ext X (ext p (ext b (ext n (ext H (ext s (ext t (ext v ρ))))))))))))))))
  let del : Laver.Arith.Sub 28 28 := fun j => if j.val = 16 then .num 0 else .var j
  have move (f : Form 28) (hf : f = f.sub del) : sat (env x) f → sat (env y) f := by
    rw [hf,sat_sub,sat_sub]
    have eq : (fun j => val (env x) (del j)) = (fun j => val (env y) (del j)) := by
      funext j
      match j with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩
      | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩
      | ⟨15,_⟩ | ⟨16,_⟩ => rfl
      | ⟨j+17,_⟩ => unfold del; split <;> rfl
    rw [eq]
    exact id
  simp only [parameters,consTests,sat_read] at h ⊢
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,Eq.refl (num 0 : M)⟩
  · exact move (readF (radix (.var 14) (.var 13)) (.var 9) (.var 15) (.var 6)) rfl h.2.2.2.1
  · exact move (visitTest (.var 14) (.var 13) (.var 12) (.var 11) (.var 8) (.var 7)
      (.var 4) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0)) rfl h.2.2.2.2.1

end LTF.LA5

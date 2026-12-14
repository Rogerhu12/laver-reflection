import LTF.TOP3.CommandSign

/-! Actual prices for the three propositional axiom schemes. Formulas
are represented only by their two commands. In particular the arguments
of S need not be Boolean or admit simultaneous decisions. -/

namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {A B C U V X Y Z T : Sign F} {n : M}

local infixr:37 " ⋏ " => Test.both

theorem Arrow.introduce (f : Arrow A B C)
    (cl : Closes n ((D ⋏ A.pos) ⋏ B.neg)) : Closes (S n) (D ⋏ C.neg) :=
  Reject.prove (C := C) f (fun e p => cl e ⟨⟨p.1,p.2.1⟩,p.2.2⟩)

theorem Arrow.block (f : Arrow A B C) {w v : W}
    (step : F.Step (num 1) w v) (yes : A.pos w) (no : B.neg w) : C.neg v :=
  C.reject.now (P := A.pos ⋏ B.neg) (Reject.clash f) step ⟨yes,no⟩

theorem k (f : Arrow A U X) (g : Arrow B A U) :
    Closes (num 2) (D ⋏ X.neg) := by
  rw [numeral 1,numeral 0]
  apply f.introduce
  apply g.introduce
  exact fun _ p => A.reject.clash p.1.1.2 p.2

theorem sRule (f : Arrow X Y T) (g : Arrow U V Y) (h : Arrow A C V)
    (u : Arrow A B U) (x : Arrow A Z X) (z : Arrow B C Z) :
    Closes (num 5) (D ⋏ T.neg) := by
  rw [numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
  apply f.introduce
  apply g.introduce
  apply h.introduce
  let P := ((((D ⋏ X.pos) ⋏ U.pos) ⋏ A.pos) ⋏ C.neg)
  have deny : Closes (num 1) (P ⋏ B.pos) := by
    intro w v e p
    have r := z.block e p.2 p.1.2
    exact Reject.clash x ⟨A.pos.stable e p.1.1.2,r⟩
      (X.pos.stable e p.1.1.1.1.2)
  intro w v e p
  have len : F.Step (S (num 1)) w v := by rw [numeral 0]; exact e
  have r := B.reject.abstracted deny len p
  exact Reject.clash u ⟨A.pos.stable len p.1.2,r⟩ (U.pos.stable len p.1.1.2)

theorem contra (f : Arrow X Y T) (g : Arrow A B Y) (x : Arrow V U X)
    (u : U.pos = A.neg) (v : V.pos = B.neg) :
    Closes (num 3) (D ⋏ T.neg) := by
  rw [numeral 2,numeral 1,numeral 0]
  apply f.introduce
  apply g.introduce
  intro w y e p
  have aux : ∀ {z}, A.pos z → U.pos z → False := by
    rw [u]
    exact A.reject.clash
  have step : F.Step (num 1) w y := by rw [numeral 0]; exact e
  have ne := U.reject.now (P := A.pos) aux step p.1.2
  have hit : V.pos y := by rw [v]; exact B.neg.stable step p.2
  exact Reject.clash x ⟨hit,ne⟩ (X.pos.stable step p.1.1.2)

#print axioms k
#print axioms sRule
#print axioms contra
end LTF.TOP3.Command

import LTF.B.FromTape.Paired
import LTF.B.FromTape.ChangeNames

/-! The two ordinary variable-value rows produce opposite orientations
of equality. Derive symmetry in the target logic for arbitrary internal
names. Neither name is required to be fresh or standard. -/
namespace LTF.B.FromTape.Witness.Paired
open LTF.A.Model
open Source (equal impS Change)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {x y z : M}

/-- Closing the third name identifies it with the original left name,
so the conclusion has a reflexive premise. -/
private theorem closeLast (hx : x ≠ z) (hy : y ≠ z) :
    Rename z x (impS (equal x y) (impS (equal x z) (equal y z)))
      (impS (equal x y) (impS (equal x x) (equal y x))) := by
  have px : Change z x x x := .inr ⟨hx,rfl⟩
  have py : Change z x y y := .inr ⟨hy,rfl⟩
  have pz : Change z x z x := .inl ⟨rfl,rfl⟩
  exact ((ChangeNames.eqF px py).imp
    ((ChangeNames.eqF px pz).imp (ChangeNames.eqF py pz))).rename

private theorem reverseEq (x y : M) : Implies (equal x y) (equal y x) := by
  let z := pair x y
  have hx : x ≠ z := by
    intro e
    have h : lt x z := fst_lt_pair _ _
    rw [e] at h
    exact lt_irrefl _ h
  have hy : y ≠ z := by
    intro e
    have h : lt y z := snd_lt_pair _ _
    rw [e] at h
    exact lt_irrefl _ h
  have w := Syntax.eqF x y
  have v := Syntax.eqF y x
  have u := Syntax.eqF x x
  have a := Syntax.eqF x z
  have b := Syntax.eqF y z
  have r : Rename x y (equal x z) (equal y z) :=
    (ChangeNames.eqF (x := x) (y := y) (i := x) (u := y) (j := z) (v := z)
      (.inl ⟨rfl,rfl⟩) (.inr ⟨hx.symm,rfl⟩)).rename
  have p := Prov.ax (Logical.replaceRule (WellFormed.fromForm a) r.1 r.2)
    (Syntax.imp w (Syntax.imp a b))
  have q := Prov.gen z p (Syntax.imp w (Syntax.imp a b))
  have h := (closeLast hx hy).specialize (Syntax.imp w (Syntax.imp a b))
    (Syntax.imp w (Syntax.imp u v))
  have d := Prov.mp h.2.2 q (Syntax.imp w (Syntax.imp u v))
  have l : Local [equal x y] (impS (equal x x) (equal y x)) :=
    .mp (.leaf (Syntax.imp w (Syntax.imp u v)) d) (.hyp w)
  exact ⟨w,v,(Local.discharge w (.mp l (.leaf u (Prov.ax (Logical.reflRule x) u)))).closed⟩

theorem symmetry (x y : M) : Pad.Both (equal x y) (equal y x) :=
  ⟨reverseEq x y,reverseEq y x⟩

theorem variableAt {C : M} (wc : Formed C) (x y : M) :
    MatrixEnv.Bi C (equal x y) (equal y x) := by
  have lift {a b : M} (p : Implies a b) : Under C a b := by
    have w := Syntax.imp p.1 p.2.1
    exact ⟨wc,w,(Local.discharge wc (.leaf w p.2.2)).closed⟩
  exact ⟨lift (reverseEq x y),lift (reverseEq y x)⟩

#check variableAt
#print axioms variableAt
end LTF.B.FromTape.Witness.Paired

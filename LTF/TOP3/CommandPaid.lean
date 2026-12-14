import LTF.TOP3.WireLast
import LTF.TOP3.CommandWire

/-! Charge the final check separately, without changing the original
counter. A complete negative test is now allowed to take as many
steps as the entire internal output code. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d u x y q o : M}

def InitialCost (d : M) (D : Test F) (s : M → Sign F) (k : Nat) :=
  ∀ q z, Wire.Occurs d q (one k z) → Checked (singleton q (one k z)) q →
    Valid D s (Wire.price q (one k z)) q

private theorem sameInitialCost {v : M} (e : singleton q o = row x (one 0 y) v) : o = y := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj r).2).1

private theorem notFinalRule {v z : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) v) : False := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj r).1)

theorem paid (g : Logic d D s R) (t : Transport d D s R)
    (zf : InitialCost d D s 7) (scheme : InitialCost d D s 8) : Wire.Charged d (Valid D s) := by
  intro q o hit ok
  let r := singleton q o
  have z : Head r := checkedHead (ext r (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have useHead (u : M) (tag : Head u) (e : singleton q o = u) :
      Valid D s (Wire.price q o) q := by
    cases tag with
    | logic _ _ _ _ h =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact Closes.weaken (logicalAt g t h hit ok)
        (le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 2^5))) (Wire.baseRoom ..)) path bad
    | zf _ _ a =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact zf q a hit ok path bad
    | scheme _ _ m =>
      have eq := sameInitialCost e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact scheme q m hit ok path bad
    | mp _ _ _ _ _ => exact (notFinalRule (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (notFinalRule (k := 2) (by decide) e).elim
  intro w v path bad
  exact useHead r z rfl path bad

theorem terminal (g : Logic d D s R) (t : Transport d D s R)
    (zf : InitialCost d D s 7) (scheme : InitialCost d D s 8) (ok : Checked d q)
    {w v} (path : F.Step d w v) (start : D w)
    (against : ∀ y, F.Step q w y → (s q).neg y) : False := by
  obtain ⟨n,l,c⟩ := Wire.withOutput g.calculus.rules (paid g t zf scheme)
    (Segment.suffix (drops_start _)) ok
  rw [add_comm] at l
  obtain ⟨z,e,_⟩ := F.cut path l
  obtain ⟨y,a,b⟩ := F.split e
  exact c b ⟨D.stable a start,against y a⟩

#print axioms terminal
end LTF.TOP3.Command

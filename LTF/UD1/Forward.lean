import LTF.UD1.CellView

/-! Specialize the same encoder without capture. Open the result first
to permit queries in which 122 occurs in the column position. -/
set_option maxRecDepth 8192
namespace LTF.UD1.Forward
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def access (a b x : Nat) := imp (conj (conj (mem a 70) (mem b 70)) (mem x 70))
  (imp (represents a b x) (entry a b x))

def rearrange : Rule encode (all 122 (all 121 (all 120 (access 120 121 122)))) := by
  have h : Seq [encode] encode := Seq.top
  have a := Seq.gen 120 h.spec.spec.spec (fresh (by decide +kernel))
  have b := Seq.gen 121 a (fresh (by decide +kernel))
  exact (Seq.gen 122 b (fresh (by decide +kernel))).intro.proof

def at121_122_123 : Rule encode (access 121 122 123) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 123))) :=
    recast (h.inst 123 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 122 123)) :=
    recast (t.inst 122 (by decide +kernel)) (by decide +kernel)
  exact (u.inst 121 (by decide +kernel)).intro.proof

def at120_121_124 : Rule encode (access 120 121 124) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 124))) :=
    recast (h.inst 124 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 121 124)) :=
    t.spec
  exact (u.spec).intro.proof

def at120_122_125 : Rule encode (access 120 122 125) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 125))) :=
    recast (h.inst 125 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 122 125)) :=
    recast (t.inst 122 (by decide +kernel)) (by decide +kernel)
  exact (u.spec).intro.proof

def at120_123_126 : Rule encode (access 120 123 126) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 126))) :=
    recast (h.inst 126 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 123 126)) :=
    recast (t.inst 123 (by decide +kernel)) (by decide +kernel)
  exact (u.spec).intro.proof

def at124_125_126 : Rule encode (access 124 125 126) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 126))) :=
    recast (h.inst 126 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 125 126)) :=
    recast (t.inst 125 (by decide +kernel)) (by decide +kernel)
  have w : Seq [encode] (access 124 125 126) := recast (u.inst 124 (by decide +kernel)) (by decide +kernel)
  exact w.intro.proof

def at120_124_126 : Rule encode (access 120 124 126) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 126))) :=
    recast (h.inst 126 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 124 126)) :=
    recast (t.inst 124 (by decide +kernel)) (by decide +kernel)
  exact (u.spec).intro.proof

def at120_124_125 : Rule encode (access 120 124 125) := by
  have h : Seq [encode] (all 122 (all 121 (all 120 (access 120 121 122)))) := ⟨rearrange⟩
  have t : Seq [encode] (all 121 (all 120 (access 120 121 125))) :=
    recast (h.inst 125 (by decide +kernel)) (by decide +kernel)
  have u : Seq [encode] (all 120 (access 120 124 125)) :=
    recast (t.inst 124 (by decide +kernel)) (by decide +kernel)
  exact (u.spec).intro.proof

end LTF.UD1.Forward

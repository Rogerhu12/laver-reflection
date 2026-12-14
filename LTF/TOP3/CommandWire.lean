import LTF.TOP3.CommandCases

/-! Logical origins cost at most five command steps. All the cases are
read from the same checker, tape and output. The remaining origin inputs
are restricted to the actual ZF and embedding entries. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d a b c x y u q o i : M}

abbrev singleton (q o : M) := row q (one 0 o) (num 0)

theorem belowHost (hit : Wire.Occurs d q o) : le (singleton q o) d := by
  obtain ⟨_,v,g⟩ := hit
  exact le_trans (Wire.singleLe _ _ v) (lt_succ.mp g.2.1)

theorem costFloor (q o : M) : le (num 5) (singleton q o) := by
  rw [numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
  have a : le (S (num 0)) (pair o (num 0)) := succ_le_of_lt (snd_lt_pair _ _)
  have b : le (S (S (num 0))) (one 0 o) :=
    succ_le_of_lt (lt_of_le_of_lt a (snd_lt_pair _ _))
  have c := succ_le_of_lt (lt_of_le_of_lt b (fst_lt_pair _ (num 0)))
  have h := succ_le_of_lt (lt_of_le_of_lt c (snd_lt_pair q _))
  have j := succ_le_of_lt (lt_of_le_of_lt h (snd_lt_pair (num 0) _))
  exact le_trans j (le_of_lt (fst_lt_pair ..))

private theorem annotation (q o : M) : lt o (singleton q o) := by
  have a : lt o (one 0 o) := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have c := lt_trans a (fst_lt_pair _ (num 0))
  have e := lt_trans c (snd_lt_pair q _)
  exact lt_trans (lt_trans e (snd_lt_pair ..)) (fst_lt_pair ..)

theorem logicalAt (g : Logic d D s R) (t : Transport d D s R)
    (hi : lt i (num 7)) (hit : Wire.Occurs d q (pair i b))
    (ok : Checked (singleton q (pair i b)) q) :
    Valid D s (num 5) q := by
  let r := singleton q (pair i b)
  let ρ : Fin 8 → M := ext q (ext r (fun _ => num 0))
  have pass : sat ρ (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  have l := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  intro w v path bad
  obtain ⟨_,h|h⟩ := Register.source ρ pass q (num 0) i b hi rfl
  · exact direct g t (LA2.Checker.splitLogical h) l
      (lt_of_lt_of_le (annotation q (pair i b)) (belowHost hit)) path bad
  · exact compiled g t h l path bad

theorem logical (g : Logic d D s R) (t : Transport d D s R)
    (hi : lt i (num 7)) (hit : Wire.Occurs d q (pair i b))
    (ok : Checked (singleton q (pair i b)) q) :
    Valid D s (singleton q (pair i b)) q :=
  Closes.weaken (logicalAt g t hi hit ok) (costFloor q (pair i b))

def Origin (d : M) (D : Test F) (s : M → Sign F) (k : Nat) :=
  ∀ q z, Wire.Occurs d q (one k z) → Checked (singleton q (one k z)) q →
    Valid D s (singleton q (one k z)) q

private theorem sameOrigin {v : M} (e : singleton q o = row x (one 0 y) v) : o = y := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj r).2).1

private theorem notRule {v z : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) v) : False := by
  have r := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj r).1)

theorem origins (g : Logic d D s R) (t : Transport d D s R)
    (zf : Origin d D s 7) (scheme : Origin d D s 8) : Wire.Each d (Valid D s) := by
  intro q o hit ok
  let r := singleton q o
  have z : Head r := checkedHead (ext r (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have useHead (u : M) (tag : Head u) (e : singleton q o = u) :
      Valid D s (singleton q o) q := by
    cases tag with
    | logic _ _ _ _ h =>
      have eq := sameOrigin e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact logical g t h hit ok path bad
    | zf _ _ a =>
      have eq := sameOrigin e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact zf q a hit ok path bad
    | scheme _ _ m =>
      have eq := sameOrigin e
      rw [eq] at hit ok ⊢
      intro w v path bad
      exact scheme q m hit ok path bad
    | mp _ _ _ _ _ => exact (notRule (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (notRule (k := 2) (by decide) e).elim
  intro w v path bad
  exact useHead r z rfl path bad

theorem onTape (g : Logic d D s R) (t : Transport d D s R)
    (zf : Origin d D s 7) (scheme : Origin d D s 8)
    (ok : Checked d q) : Valid D s d q :=
  Wire.conclude g.calculus.rules (origins g t zf scheme) ok

#print axioms logical
#print axioms onTape
end LTF.TOP3.Command

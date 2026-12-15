import LTF.RULES.OnePointRefinedChecked

/-! Read the actual conclusion field through every channel of the
unchanged checker. The two pairing layers of its tape bound that
conclusion by the earlier fixed literal bound. -/
namespace LTF.RULES.OnePoint.Refined
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.F.Internal (skip)
variable {M : Type} [Ops M] [IsPA M]

theorem conclusionSmall {d q : M} (checked : Checked d q)
    (small : lt d RefinedBounds.proofLimit) : lt q RefinedBounds.limit := by
  have head : Head d :=
    checkedHead (ext d (ext q Fin.elim0)) (.var 0) (.var 1) checked
  cases head with
  | logic out tail tag args logical =>
    let rho : Fin 8 → M :=
      ext q (ext (row out (one 0 (pair tag args)) tail) (fun _ => num 0))
    have accepted : sat rho (B.prfAt (.var 1) (.var 0)) :=
      (I.Lines.prf rho (.var 1) (.var 0)).mpr checked
    have same : q = out :=
      (LA2.Catalogue.source rho accepted out tail tag args logical rfl).1
    rw [same]
    exact RefinedBounds.rowSmall small
  | zf out tail origin =>
    let rho : Fin 8 → M :=
      ext q (ext (row out (one 0 (one 7 origin)) tail) (fun _ => num 0))
    have accepted : sat rho (B.prfAt (.var 1) (.var 0)) :=
      (I.Lines.prf rho (.var 1) (.var 0)).mpr checked
    obtain ⟨same,_⟩ := checkedZF rho accepted (a := out) (tail := tail)
      (origin := origin) rfl
    change out = q at same
    rw [← same]
    exact RefinedBounds.rowSmall small
  | scheme out tail parameter =>
    let rho : Fin 10 → M := ext q (ext (num 0) (ext parameter
      (ext (row out (one 0 (one 8 parameter)) tail) (fun _ => num 0))))
    have accepted : sat rho L1.Back.checked := by
      rw [L1.Back.checked,skip,sat_sub,skip,sat_sub,I.Lines.prf]
      exact checked
    obtain ⟨same,_⟩ := RefinedScheme.accepted rho (a := out) (tail := tail) rfl accepted
    change out = q at same
    rw [← same]
    exact RefinedBounds.rowSmall small
  | mp out tail i j body =>
    have same : q = out :=
      (decompose (P := fun _ => True) (fun _ _ _ _ => True.intro)
        (d := row out (three 1 i j body) tail)
        ⟨num 0,drops_start _⟩ checked rfl).1
    rw [same]
    exact RefinedBounds.rowSmall small
  | gen out tail i x body =>
    have same : q = out := (generalization checked rfl).1
    rw [same]
    exact RefinedBounds.rowSmall small

#print axioms conclusionSmall
end LTF.RULES.OnePoint.Refined

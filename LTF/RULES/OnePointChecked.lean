import LTF.RULES.OnePointScheme
import LTF.I.References
import LTF.LZ.Horn

/-! The unchanged checker is sound for the diagnostic one-point
interpretation below the fixed proof bound. Induction is PA strong
induction on an arbitrary internal tape code. Mixed MP keeps both
genuine certified components and never assumes a new appended check. -/
namespace LTF.RULES.OnePoint
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.B.HeadCheck LTF.I.References
open LTF.F.Internal (skip)
variable {M : Type} [Ops M] [IsPA M]

private theorem checkedDefined : Definable₂ (Checked (M := M)) := by
  unfold Definable₂ Checked
  apply dp_sat
  intro i
  refine Fin.cases (dt_var 0) (fun j => ?_) i
  exact Fin.cases (dt_var 1) (fun j => Fin.elim0 j) j

private theorem inductionDefined :
    Definable (fun d : M =>
      ∀ q, Checked d q → lt d Bounds.proofLimit → Holds q) := by
  unfold Definable
  apply dp_all
  apply dp_imp (app₂ checkedDefined (dt_var 1) (dt_var 0))
  apply dp_imp (dp_lt (dt_var 1) (dt_const Bounds.proofLimit))
  exact app₁ holdsDefined (dt_var 0)

theorem checkedZF (rho : Fin 8 → M)
    (checked : sat rho (B.prfAt (.var 1) (.var 0)))
    {a tail origin : M}
    (shape : rho 1 = row a (one 0 (one 7 origin)) tail) :
    a = rho 0 ∧ Runs B.Raw.zf (pair origin (rho 0)) (num 1) := by
  rw [B.prfAt,satUnion,satUnion] at checked
  rcases checked with direct | horn | splice
  · rw [satGraph,valPair] at direct
    exact LZ.directChecked shape direct
  · exact LZ.Catalogue.fixedSource rho (.var 1) (.var 0) horn a tail origin shape
  · exact (L1.ZFStep.noSplice rho a (one 7 origin) tail shape splice).elim

/-- No standard proof length, formula syntax, trial or semantic
induction hypothesis is an input to this theorem. -/
theorem checkedSmall {d q : M} (checked : Checked d q)
    (small : lt d Bounds.proofLimit) : Holds q := by
  have all : ∀ q, Checked d q → lt d Bounds.proofLimit → Holds q := by
    apply strong_induction_on d inductionDefined
    intro t ih q checked small
    have read (u a : M) (earlier : lt u t) (ok : Checked u a) : Holds a :=
      ih u earlier a ok (lt_trans earlier small)
    have head : Head t :=
      checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) checked
    cases head with
    | logic out tail tag args logical =>
      let rho : Fin 8 → M :=
        ext q (ext (row out (one 0 (pair tag args)) tail) (fun _ => num 0))
      have accepted : sat rho (B.prfAt (.var 1) (.var 0)) :=
        (I.Lines.prf rho (.var 1) (.var 0)).mpr checked
      exact acceptedLogical rho accepted logical rfl
    | zf out tail origin =>
      let rho : Fin 8 → M :=
        ext q (ext (row out (one 0 (one 7 origin)) tail) (fun _ => num 0))
      have accepted : sat rho (B.prfAt (.var 1) (.var 0)) :=
        (I.Lines.prf rho (.var 1) (.var 0)).mpr checked
      obtain ⟨same,run⟩ := checkedZF rho accepted (a := out) (tail := tail)
        (origin := origin) rfl
      change out = q at same
      have short : lt q Bounds.limit := by
        rw [← same]
        exact Bounds.rowSmall small
      exact Bounds.smallZF run short
    | scheme out tail parameter =>
      let rho : Fin 10 → M := ext q (ext (num 0) (ext parameter
        (ext (row out (one 0 (one 8 parameter)) tail) (fun _ => num 0))))
      have accepted : sat rho L1.Back.checked := by
        rw [L1.Back.checked,skip,sat_sub,skip,sat_sub,I.Lines.prf]
        exact checked
      obtain ⟨same,large⟩ := Scheme.accepted rho (a := out) (tail := tail) rfl accepted
      change out = q at same
      have short : lt q Bounds.limit := by
        rw [← same]
        exact Bounds.rowSmall small
      exact (not_lt_of_le large short).elim
    | mp out tail i j body =>
      obtain ⟨_,u,v,_,_,left,right⟩ := decompose read
        (d := row out (three 1 i j body) tail)
        ⟨num 0,drops_start _⟩ checked rfl
      have major : Holds (impCode body q) := by
        rcases left with yes | ⟨f,g,s,k,b,_,_,_,hf,hg⟩
        · exact yes.2.2
        · exact mp hf.2.2 hg.2.2
      have minor : Holds body := by
        rcases right with yes | ⟨c,s,r,z,_,_,_,yes⟩
        · exact yes.2.2
        · exact yes.2.2
      exact mp major minor
    | gen out tail i x body =>
      obtain ⟨_,shape,u,drop,accepted⟩ := generalization checked rfl
      have earlier : lt u (row out (three 2 i x body) tail) :=
        lt_of_le_of_lt (lt_succ.mp drop.2.1) (snd_lt_pair _ _)
      rw [shape]
      exact universalIntro x (read u body earlier accepted)
  exact all q checked small

#print axioms checkedSmall
end LTF.RULES.OnePoint

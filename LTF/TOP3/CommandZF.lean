import LTF.TOP3.CommandPaid
import LTF.TOP3.PriorLiteral
import LTF.H6.PieceZF

/-! Read a single ZF row of the actual tape. The two variable
schemes retain their raw checker, source, and conclusion. -/
namespace LTF.TOP3.Command.ZF
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
open LTF.B.Raw.ZACode
open LTF.B.Internal LTF.B.Internal.Replay
variable {M W : Type} [Ops M] [IsPA M] {d q z : M}
  {F : Frame M W} {D : Test F} {s : M → Sign F}

theorem source (ok : Checked (singleton q (one 7 z)) q) :
    Runs B.Raw.zf (pair z q) (num 1) := by
  let r := singleton q (one 7 z)
  let ρ : Fin 8 → M := ext q (ext r (fun _ => num 0))
  have e : ρ 1 = row q (one 0 (one 7 z)) (num 0) := rfl
  have pr : sat ρ (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  rw [B.prfAt,satUnion,satUnion] at pr
  rcases pr with direct|horn|mix
  · rw [satGraph,valPair] at direct
    exact (LZ.directChecked e direct).2
  · exact (LZ.Catalogue.fixedSource ρ (.var 1) (.var 0) horn q (num 0) z e).2
  · exact (L1.ZFStep.noSplice ρ q (one 7 z) (num 0) e mix).elim

theorem literal (a : B.ZAx) (run : Runs (fixed a) (pair z q) (num 1)) :
    z = num a.code ∧ q = num a.form.code := by
  obtain ⟨w,u,d⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons a.code a.form.code)) run
  have eq := (runId u).symm.trans (runLit d)
  rw [numCons] at eq
  exact pair_inj eq

private theorem split {a b : B.Raw.A} {x : M}
    (h : Runs (eitherA a b) x (num 1)) : Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

def Variable (q z : M) :=
  Runs (scheme 7 sepA) (pair z q) (num 1) ∨ Runs (scheme 8 replA) (pair z q) (num 1)

theorem narrow (no : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (hit : Wire.Occurs d q (one 7 z)) (ok : Checked (singleton q (one 7 z)) q) :
    Runs (fixed .ext) (pair z q) (num 1) ∨ Runs (fixed .empty) (pair z q) (num 1) ∨
    Runs (fixed .pair) (pair z q) (num 1) ∨ Runs (fixed .infinity) (pair z q) (num 1) ∨
    Runs (fixed .foundation) (pair z q) (num 1) ∨ Variable q z := by
  have src := source ok
  unfold B.Raw.zf at src
  rcases split src with a|rest
  · exact .inl a
  right
  rcases split rest with a|rest
  · exact .inl a
  right
  rcases split rest with a|rest
  · exact .inl a
  right
  rcases split rest with a|rest
  · obtain ⟨rfl,rfl⟩ := literal .union a
    exact (no (.inl hit)).elim
  rcases split rest with a|rest
  · obtain ⟨rfl,rfl⟩ := literal .power a
    exact (no (.inr hit)).elim
  rcases split rest with a|rest
  · exact .inl a
  right
  rcases split rest with a|rest
  · exact .inl a
  exact .inr (split rest)

theorem pay (a : B.ZAx) (k : Nat) (cheap : k < 2^5)
    (low : lt q d) (run : Runs (fixed a) (pair z q) (num 1))
    (f : lt (num a.form.code) d → Valid D s (num k) (num a.form.code)) :
    Valid D s (Wire.price q (one 7 z)) q := by
  have l : le (num k) (Wire.price q (one 7 z)) :=
    le_trans (le_of_lt (num_lt.mpr cheap)) (Wire.baseRoom _ _)
  rw [(literal a run).2] at low l ⊢
  intro w v path bad
  exact Closes.weaken (f low) l path bad

#print axioms narrow
#print axioms pay
end LTF.TOP3.Command.ZF

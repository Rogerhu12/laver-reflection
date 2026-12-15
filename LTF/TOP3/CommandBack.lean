import LTF.TOP3.CommandSelected
import LTF.TOP3.NameSource
import LTF.TOP3.NameKernels

/-! The arithmetic source and original selected host force a concrete
failed command on this trial. The formula, assignment, available time,
and checked occurrence all refer to the same table. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Names (written frame signs edits domain)
variable {M : Type} [Ops M] [IsPA M]

theorem selectedFailure (σ : Fin 8 → M) (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
    ∃ hd : lt (σ 5) (η 27),
      let p := zero_lt_succ (η 21)
      let L := c.toChain.series
      let T := actual η ok
      lt (num 1) (S (η 21)) ∧
      ∃ x v, (domain T p (σ 5)).ok (L.col (num 0) (num 0)) x ∧
        (∀ i, lt i (σ 5) → Env.At (σ 5) (Names.cap T p) x i (H6.Names.ord (num 0) (num 0))) ∧
        written L p v (σ 5) ∧
        Logic (σ 5) (Test.top (frame L p (σ 5))) (signs L p v hd) (edits T p (σ 5)).under ∧
        (∀ w z : Names.World L p (σ 5), (frame L p (σ 5)).Step q w z → (signs L p v hd q).neg z) ∧
          Fault L (domain T p (σ 5)) (σ 5) v := by
  obtain ⟨q,src,chk,η,ok,tag,cnt,c,hd,p₁,x,v,a,values,g,f,back⟩ := selectedTest σ sel
  let T := actual η ok
  let p := zero_lt_succ (η 21)
  let L := c.toChain.series
  let J : Names.Decode.Setup T (S (η 21)) (η 27) (S (σ 4)) (η 29) (σ 5) v :=
    ⟨c.toChain,p,p₁,hd,g,f⟩
  have rejected (w z : Names.World L p (σ 5))
      (step : (frame L p (σ 5)).Step q w z) : (signs L p v hd q).neg z :=
    Names.Decode.source J (Names.kernels g hd f p₁) (selectedHost σ sel) src chk step
  exact ⟨q,src,chk,η,ok,tag,cnt,c,hd,p₁,x,v,a,values,g,f,rejected,back (fun w z _ _ => rejected w z)⟩

#print axioms selectedFailure
end LTF.TOP3.Command

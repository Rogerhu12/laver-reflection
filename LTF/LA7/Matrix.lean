import LTF.LA7.Signs
import LTF.LA7.Zero

/-! A07. Preserve all four witnesses, including the very same matrix
code and the same assignments in every bottom interpretation. -/
namespace LTF.LA7
open Laver.Arith
open LaverReflection (slot)
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open LTF.Endpoint
open LTF.B.Internal (pairT nodeT)
open Transport (erase nameTail tailAt)

set_option maxRecDepth 4096

/-- Commute the substitution at counter zero with the move from
five fields to nine. The leading list slot stays bound. -/
theorem lastEq (p : Form 7) :
    Block.last (p.sub Block.fields.up.up) = (p.sub (erase 1)).sub Block.fields.up := by
  unfold Block.last Block.atCount
  rw [B.Internal.seqForm, B.Internal.seqForm]
  apply congrArg (fun s => p.sub s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  · rfl

private def pack {n : Nat} (i e l a t : Form (n+4)) : Form n :=
  .ex (.ex (.ex (.ex (.and i (.and e (.and l (.and a t)))))))

private theorem erasePack (i e l a t : Form 11) :
    (pack (n := 7) i e l a t).sub (erase 1) =
      pack (n := 6) (i.sub (erase 5)) (e.sub (erase 5)) (l.sub (erase 5))
        (a.sub (erase 5)) (t.sub (erase 5)) := rfl

/-- In order from slot zero the entries are p,d,c,b,e,m,t,proof,
assignment,block. The parameter is the one conjunct that changes. -/
private def atMatrix (a : Form 10) : Form 6 :=
  pack (A.Outer.instanceGraph (.var 9) (.var 8) (.var 3))
    (.eq (.var 3) (pairT (.var 6) (.var 2)))
    (.eq (.var 6) (.add (.num 0) (.var 1))) a
    (nameTail (slot 5) (slot 8) (slot 9) 10)

private theorem erased :
    block.continuation.sub (erase 1) =
      atMatrix (B.Internal.Horn.prov I.Translate.program (nodeT 5 [.num 0,.var 2,.var 1,.var 0])) := by
  change (pack (n := 7) (A.Outer.instanceGraph (.var 10) (.var 9) (.var 3))
      (.eq (.var 3) (pairT (.var 7) (.var 2)))
      (.eq (.var 7) (.add (.var 5) (.var 1)))
      (B.Internal.Horn.prov I.Translate.program (nodeT 5 [.var 5,.var 2,.var 1,.var 0]))
      (nameTail (slot 6) (slot 9) (slot 10) 11)).sub (erase 1) = _
  rw [erasePack, A.Outer.instance_sub, B.Internal.Horn.sub_prov, tailAt] <;> rfl

private theorem selected :
    block.selected =
      atMatrix (B.Internal.Horn.prov I.Translate.program (nodeT 4 [.var 2,.var 1,.var 0])) := rfl

open LTF.A.Model (Ops IsPA sat ext sat_ex sat_and sat_sub sound)

private theorem mapMatrix {M : Type} [Ops M] [IsPA M] (ρ : Fin 6 → M)
    (u v : Form 10) (rule : Proof [] (.imp u v)) :
    sat ρ (atMatrix u) → sat ρ (atMatrix v) := by
  simp only [atMatrix, pack, sat_ex, sat_and]
  rintro ⟨b,c,d,p,i,e,l,a,t⟩
  have step := sound rule (ext p (ext d (ext c (ext b ρ))))
  rw [sat] at step
  exact ⟨b,c,d,p,i,e,l,step a,t⟩

theorem matrix (Γ : Context 9) : Proof Γ (Block.matrix block) := by
  apply I.consequence
  intro M _ _ ρ _
  rw [Block.matrix, sat]
  intro e
  rw [sat, Block.body, lastEq, Block.sign, erased, selected, sat_sub, sat_sub]
  exact mapMatrix _ _ _ (zeroBlock [] (.var 2) (.var 1) (.var 0))

theorem endAt : Proof (semanticCtx Signs.truth) (Block.matrix block) := matrix _

end LTF.LA7

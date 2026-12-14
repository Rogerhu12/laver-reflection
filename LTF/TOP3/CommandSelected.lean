import LTF.TOP3.CommandFault

/-! Select the concrete trial, the assignment and the completed sign
table at the original count. The backward implication concerns the
same translated output as the proof checker. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Names (written frame signs edits domain)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d v q : M}
  {T : Table s t}

theorem checkedColumn (c : Chain T h H l X)
    (p : lt (num 0) h) (p₁ : lt (num 1) h) (hd : lt d H)
    (no : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (proof : Checked d q) (len : le d l) :
    ∃ x v, (domain T p d).ok (c.series.col (num 0) (num 0)) x ∧
      (∀ i, lt i d → Env.At d (Names.cap T p) x i (H6.Names.ord (num 0) (num 0))) ∧
      written c.series p v d ∧
      Logic d (Test.top (frame c.series p d)) (signs c.series p v hd) (edits T p d).under ∧
      ((∀ w z : Names.World c.series p d, w.time = num 0 → w.arg = x →
        (frame c.series p d).Step q w z → (signs c.series p v hd q).neg z) →
        Fault c.series (domain T p d) d v) := by
  obtain ⟨x,a,values⟩ := Names.seed c.series p d
  obtain ⟨v,g,f⟩ := Names.compile c p hd
  exact ⟨x,v,a,values,g,f,traceBack (c := c) g hd f p₁ no proof len a⟩

theorem selectedTest (σ : Fin 8 → M) (sel : SatCtx σ H6.Pieces.selected) :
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
        ((∀ w z : Names.World L p (σ 5), w.time = num 0 → w.arg = x →
          (frame L p (σ 5)).Step q w z → (signs L p v hd q).neg z) →
          Fault L (domain T p (σ 5)) (σ 5) v) := by
  obtain ⟨q,src,proof⟩ := selectedSource _ sel
  obtain ⟨η,ok,trial,count,high,c⟩ := original sel
  have size := hostLength _ sel
  have hd := lt_of_le_of_lt size high
  have hi := baseHigh η ok
  have len := le_of_lt (lt_succ.mpr size)
  exact ⟨q,src,proof,η,ok,trial,count,c,hd,hi,checkedColumn c.toChain
    (zero_lt_succ _) hi hd (High.excludesLiterals σ sel) proof len⟩

#print axioms selectedTest
end LTF.TOP3.Command

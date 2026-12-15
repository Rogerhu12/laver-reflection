import LTF.DESCENT.TrialSlot

/-! Run the actual scheme on the internal matrix, then remove the
universal closure by induction along its own compiler trace. Only
well-formed subformulas are instantiated. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.DESCENT.Code LTF.B.HeadCheck
open LTF.B.Raw.ZACode (matrix scheme closeA sepA replA)
open LTF.LA2.Checker (WF)
open LTF.RULES
variable {M X : Type} [Ops M] [IsPA M] {p q r : M}

theorem Code.emit {k : Nat} {a : B.Raw.A} (hp : WF p) (body : Runs a p r)
    (cl : Runs closeA r q) :
    Runs (scheme k a) (pair (one k p) q) (num 1) := by
  let z := pair (one k p) q
  have id : Runs B.Raw.A.id z (pair (pair (num k) (pair p (num 0))) q) := rfl
  have arg : Runs matrix z p := RawAccess.head (RawAccess.tail (RawAccess.head id))
  have good : Runs (B.Raw.wf.comp matrix) z (num 1) := RawAccess.compose arg hp
  have result := RawAccess.compose (RawAccess.compose arg body) cl
  have eq := RawAccess.pack (RawTree.one k arg) result
  exact RawRun.ifIff.mpr ⟨_,good,num 1,rfl,.inl ⟨rfl,
    RawRun.ifIff.mpr ⟨_,id,_,eq,.inl ⟨rfl,rfl⟩⟩⟩⟩

namespace World
variable (w : World M X)

theorem unclose (hp : WF p) (run : Runs closeA p q) (valid : w.Valid q) : w.Valid p := by
  let P := fun c => WF c ∧ (w.Valid c → w.Valid p)
  have d : Definable P := by
    unfold Definable P
    apply dp_and
    · unfold WF
      apply app₂ (RawRec.runDef _) <;> definable
    exact dp_imp w.defValid (app₁ w.defValid (dt_const p))
  have step (i c : M) (h : P c) : P (each i c) := by
    refine ⟨RawTree.wfAllIntro _ h.1,fun t => h.2 ?_⟩
    intro e
    exact (w.identity h.1 e i).mp ((w.allAt i c e).mp (t e) _)
  exact (closeInduction run P d ⟨hp,fun h => h⟩ step).2 valid

theorem slicesFromScheme
    (src : ∀ q z, WF q → Runs (scheme 7 sepA) (pair z q) (num 1) → w.Valid q) :
    ∀ P, w.Represented P → G.Slice w.mem P := by
  apply w.slicesFromZero
  intro p hp e
  obtain ⟨n,bd⟩ := RawRun.total B.Raw.span p
  obtain ⟨q,cl⟩ := RawRun.total closeA (separation n p)
  have formed := wfSep n hp
  have out := src q (one 7 p) (wfClose cl formed) (Code.emit hp (sep bd) cl)
  exact (w.separationAt hp bd e).mp (w.unclose formed cl out e)

theorem imagesFromScheme
    (src : ∀ q z, WF q → Runs (scheme 8 replA) (pair z q) (num 1) → w.Valid q)
    (hp : WF p) (e : M) (a : X) (fn : G.FunctionalOn w.mem (w.binary p e) a) :
    G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  obtain ⟨n,bd⟩ := RawRun.total B.Raw.span p
  obtain ⟨q,cl⟩ := RawRun.total closeA (replacement n p)
  have formed := wfRepl n hp
  have out := src q (one 8 p) (wfClose cl formed) (Code.emit hp (repl bd) cl)
  exact (w.replacementAt hp bd e).mp (w.unclose formed cl out e) a fn

#print axioms imagesFromScheme
#print axioms slicesFromScheme
end World
end LTF.DESCENT

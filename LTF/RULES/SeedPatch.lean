import LTF.RULES.SeedAlignment
import LTF.RULES.OldKeyReading

/-! A key-invariant fixed-binder seed can patch a finite target
prefix into one global Boolean key reading. Source codes have no
target-cut restriction, and malformed source leaves remain independent. -/
namespace LTF.RULES.SeedPatch
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open DistFresh (Except)
open BinderEval (Own)
open GenericBinder
open SeedFilter (Table)
open SeedAlignment (KeyInvariant)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f g c d key k t cap p s n : M}
variable {seed : M → M → Prop}

def Represented (e cap key : M) :=
  ∃ c, lt c cap ∧ WF c ∧ Key.Graph (num 0) e c key

def Selected (seed : M → M → Prop) (i t e cap key : M) :=
  ∃ c, lt c cap ∧ WF c ∧ Key.Graph (num 0) e c key ∧ Eval seed i t e c

def Patch (seed : M → M → Prop) (h i t e cap key : M) :=
  Selected seed i t e cap key ∨
    (¬ Represented e cap key ∧ OldKeyReading.Origin h key)

theorem representedDefined (e cap : M) : Definable (Represented e cap) := by
  unfold Definable Represented
  apply dp_ex
  apply dp_and
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  apply dp_and
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply app₄ Key.defGraph
  · apply dt_const
  · apply dt_const
  · apply dt_var
  · apply dt_var

theorem selectedDefined (defined : Definable₂ seed) (i t e cap : M) : Definable (Selected seed i t e cap) := by
  unfold Definable Selected
  apply dp_ex
  apply dp_and
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  apply dp_and
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_const
    · apply dt_var
    · apply dt_var
  apply app₄ (evalDefined defined)
  · apply dt_const
  · apply dt_const
  · apply dt_const
  · apply dt_var

theorem patchDefined (defined : Definable₂ seed) (h i t e cap : M) : Definable (Patch seed h i t e cap) := by
  unfold Definable Patch
  apply dp_or
  · apply app₁ (selectedDefined defined i t e cap)
    apply dt_var
  apply dp_and
  · apply dp_not
    apply app₁ (representedDefined e cap)
    apply dt_var
  apply app₁ (OldKeyReading.originDefined h)
  apply dt_var

theorem atRepresentative (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (limit : ∀ a, lt a cap → lt a k) (same : Except i e g)
    (wc : WF c) (small : lt c cap) (graph : Key.Graph (num 0) g c key) :
    Patch seed h i t g cap key ↔ Eval seed i t g c := by
  constructor
  · rintro (⟨d,low,wd,other,yes⟩ | ⟨missing,_⟩)
    · exact (SeedAlignment.sameKey defined stable table wd wc
        (limit d low) (limit c small)
        same same other graph).mp yes
    · exact (missing ⟨c,small,wc,graph⟩).elim
  · exact fun yes => .inl ⟨c,small,wc,graph,yes⟩

theorem targetRead (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (limit : ∀ a, lt a cap → lt a k) (same : Except i e g)
    (wc : WF c) (small : lt c cap) (graph : Key.Graph (num 0) g c key) :
    BooleanValue.Truth (Patch seed h i t g cap) key ↔ Eval seed i t g c := by
  let R := fun c => ∀ key, WF c → lt c cap →
    Key.Graph (num 0) g c key →
      (BooleanValue.Truth (Patch seed h i t g cap) key ↔ Eval seed i t g c)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · apply app₁ NormImages.wfDefined
      apply dt_var
    apply dp_imp
    · apply dp_lt
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₄ Key.defGraph
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_iff
    · apply app₁ (BooleanValue.truthDef (patchDefined defined h i t g cap))
      apply dt_var
    apply app₄ (evalDefined defined)
    · apply dt_const
    · apply dt_const
    · apply dt_const
    · apply dt_var
  suffices R c from this key wc small graph
  apply strong_induction_on c dp
  intro c ih key wc small graph
  have atLeaf (leaf : Free.Leaf c) :
      BooleanValue.Truth (Patch seed h i t g cap) key ↔ Eval seed i t g c :=
    (BooleanValue.truthLeaf (patchDefined defined h i t g cap) (Key.leaf graph leaf)).trans
      (atRepresentative defined stable table limit same wc small graph)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases wc
  rcases kind with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (patchDefined defined h i t g cap) q).trans
      ((not_congr (ih a (Choice.negSmall a) q wa
        (lt_trans (Choice.negSmall a) small) child)).trans (evalNeg defined a).symm)
  · obtain ⟨q,r,rfl,left,right⟩ := graph.imp
    exact (BooleanValue.truthImplication (patchDefined defined h i t g cap) q r).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) q wa
          (lt_trans (Choice.leftSmall 3 a b) small) left)
        (ih b (Choice.rightSmall 3 a b) r wb
          (lt_trans (Choice.rightSmall 3 a b) small) right)).trans
        (evalImp defined a b).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

/-- Only genuinely shared source leaves require a new comparison.
Every other WF source leaf uses its old global origin; non-WF source
marks are retained outside the pullback family. -/
theorem pull (defined : Definable₂ seed) (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) f)
    (matching : ∀ a b key, lt a cap → WF a → WF b → Free.Leaf b →
      Key.Graph (num 0) g a key → Key.Graph (num 0) f b key →
        (Free.Positive (names h) (chart selector) b f → Eval seed i t g a) ∧
        (Free.Negative (names h) (chart selector) b f → ¬ Eval seed i t g a))
    (n : M) :
    ∃ w, Free.Compatible p s n f w ∧
      ∀ b key, lt b n → WF b → Key.Graph (num 0) f b key →
        (bit w b ↔ BooleanValue.Truth (Patch seed h i t g cap) key) := by
  obtain ⟨bound,low⟩ := CodeMap.bounded (Key.defined (num 0) f)
    (Key.morphism (num 0) f) n
  obtain ⟨v,table⟩ := BooleanValue.complete (patchDefined defined h i t g cap) bound
  have asserted (b key : M) (small : lt b n) (wb : WF b) (leaf : Free.Leaf b)
      (graph : Key.Graph (num 0) f b key) :
      (mark p b f → bit v key) ∧ (mark s b f → ¬ bit v key) := by
    have read := (table.read (low b key small graph)).trans
      (BooleanValue.truthLeaf (patchDefined defined h i t g cap) (Key.leaf graph leaf))
    constructor
    · intro hit
      have yes := live.positive (Free.byPositive hit)
      apply read.mpr
      by_cases represented : Represented g cap key
      · obtain ⟨a,lower,wa,other⟩ := represented
        exact .inl ⟨a,lower,wa,other,
          (matching a b key lower wa wb leaf other graph).1 yes⟩
      · exact .inr ⟨represented,⟨b,f,wb,admitted,graph,yes⟩⟩
    · intro hit bitAt
      have no := live.negative (Free.byNegative hit)
      rcases read.mp bitAt with ⟨a,lower,wa,other,yes⟩ | ⟨_,origin⟩
      · exact (matching a b key lower wa wb leaf other graph).2 no yes
      · exact OldKeyReading.negativeLeaf wb admitted graph leaf no
          ((OldKeyReading.truthLeaf (Key.leaf graph leaf)).mpr origin)
  obtain ⟨w,compatible,reads⟩ := CodeMap.pullFamily
    (Key.defined (num 0) f) NormImages.wfDefined (Key.morphism (num 0) f)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun b key small _ graph => low b key small graph) table.1 asserted
  exact ⟨w,compatible,fun b key small wb graph =>
    (reads b key small wb graph).trans (table.read (low b key small graph))⟩

theorem sourceSigns (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (limit : ∀ a, lt a cap → lt a k) (same : Except i e g)
    (wc : WF c) (small : lt c cap) (wb : WF d)
    (admitted : Assignment.Admissible (names h) f)
    (left : Key.Graph (num 0) g c key) (right : Key.Graph (num 0) f d key)
    (matching : ∀ a b key, lt a cap → WF a → WF b → Free.Leaf b →
      Key.Graph (num 0) g a key → Key.Graph (num 0) f b key →
        (Free.Positive (names h) (chart selector) b f → Eval seed i t g a) ∧
        (Free.Negative (names h) (chart selector) b f → ¬ Eval seed i t g a)) :
    (Free.Positive (names h) (chart selector) d f → Eval seed i t g c) ∧
    (Free.Negative (names h) (chart selector) d f → ¬ Eval seed i t g c) := by
  have read := targetRead defined stable table limit same wc small left
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp yes
    obtain ⟨w,compatible,reads⟩ := pull defined live admitted matching (S d)
    exact read.mp ((reads d key (lt_succ_self d) wb right).mp
      ((forced w compatible).mpr trivial))
  · intro no yes
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp no
    obtain ⟨w,compatible,reads⟩ := pull defined live admitted matching (S d)
    exact (forced w compatible).mp
      ((reads d key (lt_succ_self d) wb right).mpr (read.mpr yes))

#print axioms targetRead
#print axioms pull
#print axioms sourceSigns
end LTF.RULES.SeedPatch

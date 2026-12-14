import LTF.RULES.MultiArchive
import LTF.RULES.OldKeyReading

/-! An archive of source pairs gives one global Boolean key reading.
Trimming above a degree and adding a head at that degree preserves
every Boolean combination of strictly lower-degree source leaves. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive out root c f key chosen r : M}

def Terminal (h archive key : M) :=
  OldKeyReading.Origin h key ∨ Image archive key

theorem terminalUniform (h : M) : Definable₂ (Terminal h) := by
  unfold Definable₂ Terminal
  exact dp_or (app₁ (OldKeyReading.originDefined h) (dt_var 1))
    (app₂ imageDefined (dt_var 0) (dt_var 1))

theorem terminalDefined (h archive : M) : Definable (Terminal h archive) := by
  unfold Definable
  exact app₂ (terminalUniform h) (dt_const archive) (dt_var 0)

def Truth (h archive key : M) :=
  BooleanValue.Truth (Terminal h archive) key

theorem truthUniform (h : M) : Definable₂ (Truth h) := by
  unfold Definable₂ Truth BooleanValue.Truth BooleanValue.Table Free.Laws negCode atom S
  repeat' first
    | apply app₂ (terminalUniform h)
    | apply app₁ BooleanValue.terminalDef
    | apply dp_bit
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem truthDefined (h archive : M) : Definable (Truth h archive) := by
  unfold Definable
  exact app₂ (truthUniform h) (dt_const archive) (dt_var 0)

theorem truthLeaf (leaf : Free.Leaf key) :
    Truth h archive key ↔ Terminal h archive key :=
  BooleanValue.truthLeaf (terminalDefined h archive) leaf

def Read (h archive c f : M) :=
  ∃ key, Key.Graph (num 0) f c key ∧ Truth h archive key

theorem readUniform (h : M) :
    Definable₄ (fun archive c f _ => Read h archive c f) := by
  unfold Definable₄ Read
  apply dp_ex
  exact dp_and
    (app₄ Key.defGraph (dt_const (num 0)) (dt_var 3) (dt_var 2) (dt_var 0))
    (app₂ (truthUniform h) (dt_var 1) (dt_var 0))

theorem defined (h archive : M) : Definable₂ (Read h archive) := by
  unfold Definable₂
  exact app₄ (R := fun archive c f (_ : M) => Read h archive c f) (readUniform h)
    (dt_const archive) (dt_var 0) (dt_var 1) (dt_const (num 0))

theorem readAt (graph : Key.Graph (num 0) f c key) :
    Read h archive c f ↔ Truth h archive key := by
  constructor
  · rintro ⟨q,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

/-- The comparison is by source degree, not by the numeric value of a
key. It holds at arbitrary query assignments and for the full Hull. -/
theorem Update.lowerTruth (update : Update archive r root e out)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) e root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    Truth h out key ↔ Truth h archive key := by
  let P := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (Truth h out key ↔ Truth h archive key)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff
      (app₂ (truthUniform h) (dt_const out) (dt_var 0))
      (app₂ (truthUniform h) (dt_const archive) (dt_var 0))
  suffices P c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      Truth h out key ↔ Truth h archive key := by
    have images := update.lowImage formed degree origin
      (RankBoolean.leafFamily member leaf) graph
    have terminals : Terminal h out key ↔ Terminal h archive key :=
      or_congr Iff.rfl images
    exact (truthLeaf (h := h) (archive := out) (Key.leaf graph leaf)).trans
      (terminals.trans
        (truthLeaf (h := h) (archive := archive) (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined h out) q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative (terminalDefined h archive) q).symm)
  · obtain ⟨q,s,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined h out) q s).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) s children.2 right)).trans
        (BooleanValue.truthImplication (terminalDefined h archive) q s).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem Update.lowerRead (update : Update archive r root e out)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) e root chosen)
    (member : RankBoolean.Hull r c) :
    Read h out c f ↔ Read h archive c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((update.lowerTruth formed degree origin member graph).trans (readAt graph).symm)

#print axioms truthUniform
#print axioms readUniform
#print axioms Update.lowerTruth
#print axioms Update.lowerRead
end LTF.RULES.MultiArchive

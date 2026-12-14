import LTF.RULES.KeyArchive
import LTF.RULES.OldKeyReading

/-! A finite archive is one definable global Boolean key reading.
Trimming above a degree and adding a head at that degree preserves
every Boolean combination of strictly lower-degree source leaves. -/
namespace LTF.RULES.KeyArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive out root c f key chosen r : M}

def Terminal (h e archive key : M) :=
  OldKeyReading.Origin h key ∨ Image e archive key

theorem terminalUniform (h e : M) : Definable₂ (Terminal h e) := by
  unfold Definable₂ Terminal
  exact dp_or (app₁ (OldKeyReading.originDefined h) (dt_var 1))
    (app₂ (imageDefined e) (dt_var 0) (dt_var 1))

theorem terminalDefined (h e archive : M) : Definable (Terminal h e archive) := by
  unfold Definable
  exact app₂ (terminalUniform h e) (dt_const archive) (dt_var 0)

def Truth (h e archive key : M) :=
  BooleanValue.Truth (Terminal h e archive) key

theorem truthUniform (h e : M) : Definable₂ (Truth h e) := by
  unfold Definable₂ Truth BooleanValue.Truth BooleanValue.Table Free.Laws negCode atom S
  repeat' first
    | apply app₂ (terminalUniform h e)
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

theorem truthDefined (h e archive : M) : Definable (Truth h e archive) := by
  unfold Definable
  exact app₂ (truthUniform h e) (dt_const archive) (dt_var 0)

theorem truthLeaf (leaf : Free.Leaf key) :
    Truth h e archive key ↔ Terminal h e archive key :=
  BooleanValue.truthLeaf (terminalDefined h e archive) leaf

def Read (h e archive c f : M) :=
  ∃ key, Key.Graph (num 0) f c key ∧ Truth h e archive key

theorem readUniform (h e : M) :
    Definable₄ (fun archive c f _ => Read h e archive c f) := by
  unfold Definable₄ Read
  apply dp_ex
  exact dp_and
    (app₄ Key.defGraph (dt_const (num 0)) (dt_var 3) (dt_var 2) (dt_var 0))
    (app₂ (truthUniform h e) (dt_var 1) (dt_var 0))

theorem defined (h e archive : M) : Definable₂ (Read h e archive) := by
  unfold Definable₂
  exact app₄ (R := fun archive c f (_ : M) => Read h e archive c f) (readUniform h e)
    (dt_const archive) (dt_var 0) (dt_var 1) (dt_const (num 0))

theorem readAt (graph : Key.Graph (num 0) f c key) :
    Read h e archive c f ↔ Truth h e archive key := by
  constructor
  · rintro ⟨q,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

/-- The comparison is by source degree, not by the numeric value of a
key. It holds at arbitrary query assignments and for the full Hull. -/
theorem Update.lowerTruth (update : Update archive r root out)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) e root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    Truth h e out key ↔ Truth h e archive key := by
  let P := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (Truth h e out key ↔ Truth h e archive key)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff
      (app₂ (truthUniform h e) (dt_const out) (dt_var 0))
      (app₂ (truthUniform h e) (dt_const archive) (dt_var 0))
  suffices P c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      Truth h e out key ↔ Truth h e archive key := by
    have images := update.lowImage formed degree origin
      (RankBoolean.leafFamily member leaf) graph
    have terminals : Terminal h e out key ↔ Terminal h e archive key :=
      or_congr Iff.rfl images
    exact (truthLeaf (h := h) (e := e) (archive := out) (Key.leaf graph leaf)).trans
      (terminals.trans
        (truthLeaf (h := h) (e := e) (archive := archive) (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined h e out) q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative (terminalDefined h e archive) q).symm)
  · obtain ⟨q,s,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined h e out) q s).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) s children.2 right)).trans
        (BooleanValue.truthImplication (terminalDefined h e archive) q s).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem Update.lowerRead (update : Update archive r root out)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) e root chosen)
    (member : RankBoolean.Hull r c) :
    Read h e out c f ↔ Read h e archive c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((update.lowerTruth formed degree origin member graph).trans (readAt graph).symm)

#print axioms truthUniform
#print axioms readUniform
#print axioms Update.lowerTruth
#print axioms Update.lowerRead
end LTF.RULES.KeyArchive

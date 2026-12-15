import LTF.TOP2.Interface
import LTF.TOP3.Compare
import LTF.TOP3.RunPA
import LTF.H6.Rank

/-! T3-R. Decode all five bound variables of the fixed matrix in
one ambient relation. Width is an internal object, and each invocation
of the two table tests and agreement uses the same language and tables. -/
namespace LTF.TOP3.Matrix
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

def Widths (r : α → α → Prop) (e V W : α) : Prop :=
  ∀ n, InOmega r n → ∃ F S T, TOP2.Language r n F ∧
    TOP2.FullTable r n V F S ∧ TOP2.FullTable r n W F T ∧
    H6.Atomic.Agree r e n V W F S T

def Conditions (r : α → α → Prop) (K : α) : Prop :=
  InOmega r K ∧ ∃ l t, G.Limit r l ∧ G.Limit r t ∧
    (∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) ∧ r l t ∧
    ∃ V W e, H6.Rank.Stage r l V ∧ H6.Rank.Stage r t W ∧
      (H6.FiniteGraph.Maps r e V W ∧ Widths r e V W) ∧ Critical.Sem r K l e

theorem matrixAt (k : Fin m) :
    Holds r θ (matrix k).body ↔ Conditions r (θ k) := by
  let l := u (fresh m)
  let t := fresh (m+1)
  let V := u₂ (fresh (m+2))
  let W := u (fresh (m+3))
  let e := fresh (m+4)
  let q := conj (rankStage (u₃ l) V) (conj (rankStage (u₃ t) W)
    (conj (B.EmbeddingFormula.elementary e V W) (critical e (u₃ l) (u (u₄ k)))))
  let p := conj (limit l) (conj (limit t) (conj (aboveOmega l) (conj (mem l t)
    (existsF (existsF (existsF q))))))
  change Holds r θ (conj (natural k) (existsF (existsF p))).body ↔ _
  simp only [holds_conj,holds_natural,holds_ex,p,q,TOP2.holds_limit,H6.Rank.aboveAt,holds_mem,
    H6.Rank.stageAt,TOP3.holds_elementary,Critical.holds_critical,V,W,e,l,t,
    u₄,u₃,u₂,read_old,read_new,Conditions,Widths]

theorem embeddingAt :
    Holds r θ B.embedding.body ↔ Conditions r (θ 0) :=
  matrixAt (r := r) (θ := θ) (0 : Fin 1)

/-- Parameters remain explicit here, since it matters which W has a
representative in the designated raw row. -/
structure Fields (r : α → α → Prop) (K l t V W e : α) : Prop where
  natural : InOmega r K
  left : G.Limit r l
  right : G.Limit r t
  above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i
  order : r l t
  source : H6.Rank.Stage r l V
  target : H6.Rank.Stage r t W
  maps : H6.FiniteGraph.Maps r e V W
  widths : Widths r e V W
  critical : Critical.Sem r K l e

theorem holdsOfFields {l t V W e : α} (h : Fields r (θ 0) l t V W e) :
    Holds r θ B.embedding.body :=
  embeddingAt.mpr ⟨h.natural,l,t,h.left,h.right,h.above,h.order,V,W,e,h.source,h.target,
    ⟨h.maps,h.widths⟩,h.critical⟩

/-- A seed needs a cut only on the omega witness already required
for the lower limit. No additional table choices are made. -/
theorem viaSeed {l t V W e : α}
    (natK : InOmega r (θ 0)) (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (lt : r l t)
    (source : H6.Rank.Stage r l V) (target : H6.Rank.Stage r t W)
    (maps : H6.FiniteGraph.Maps r e V W) (tables : Widths r e V W)
    (seed : Critical.Seed r (θ 0) l e) :
    Holds r θ B.embedding.body :=
  embeddingAt.mpr ⟨natK,l,t,left,right,above,lt,V,W,e,source,target,
    ⟨maps,tables⟩,Critical.ofSeed seed natK above⟩

#print axioms embeddingAt
#print axioms viaSeed
end LTF.TOP3.Matrix

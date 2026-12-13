import LTF.LT3.Templates
import LTF.Endpoint.Remaining

/-! The six slots in the L1 cut. Keep the entire represented-row
certificate at W, including its comparison with the copy graph. The
other five labels remain arbitrary in the projection theorems. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (r q a)
open LTF.D.Internal.Supply (hide)
open LTF.B.EmbeddingFormula

set_option maxRecDepth 4096

abbrev R : Context 8 := a.represented :: r.qualified q

def witness : Form 9 :=
  .and (Rows.un 1 a.upper 0) (.and a.raw
    (.all (.all (a.conditions (.iff (a.member 2) a.image)))))

theorem representedEq : a.represented = .ex witness := rfl

/-- e,W,V,r',l,K,m,t,z,trial,i,d,assignment,block. -/
def P : Form 14 := Rows.un 6 witness 1

abbrev Δ : Context 14 := P :: Top.raised R 6

theorem t01 : Proof R (hide 8 6 P) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have rep : sat ρ a.represented := ctx _ (.head _)
  rw [representedEq,sat_ex] at rep
  obtain ⟨w,hw⟩ := rep
  simp only [hide,sat_ex]
  let k := pair (num 0) (ρ 0)
  refine ⟨k,LT3.bottom,w,LT3.bottom,w,LT3.bottom,?_⟩
  rw [P,LT3.unary 6]
  exact hw

theorem t02 : Proof Δ (Top.domain a) := by
  apply I.consequence
  intro M _ _ σ _
  simp only [Top.domain,sat_and]
  exact ⟨LT3.typed 6 σ 5,LT3.typed 6 σ 4,LT3.typed 6 σ 3,
    LT3.typed 6 σ 2,LT3.typed 6 σ 1,LT3.typed 6 σ 0⟩

theorem t03 : Proof Δ (Rows.un 6 a.raw 1) := by
  apply I.consequence
  intro M _ _ σ ctx
  have row : sat σ P := ctx _ (.head _)
  rw [P,LT3.unary 6,witness,sat_and,sat_and] at row
  rw [LT3.unary 6]
  exact row.2.1

/-- The antecedent testing an inductive set already fails at the
empty-set clause. The fixed natural template holds for every K. -/
theorem t05 : Proof Δ (Top.natK a) :=
  LT3.partYes (j := 6) (B.ArithGraph.natural 0) rfl

/-- The actual mapsTo test is vacuous since both the domain and
the graph have no interpreted elements, including no graph entries. -/
theorem t12 : Proof Δ (Top.functionGraph a) :=
  LT3.partYes (j := 6) (mapsTo 5 3 4) rfl

theorem noLeft : Proof [] (.neg (Top.leftLimit a)) :=
  LT3.partNo (j := 6) (limit 1) rfl

theorem noRight : Proof [] (.neg (Top.rightLimit a)) :=
  LT3.partNo (j := 6) (limit 2) rfl

theorem noBeyond : Proof [] (.neg (Top.beyond a)) :=
  LT3.partNo (j := 6) (aboveOmega 1) rfl

/-- Any *one* of the six refuted projections forces the represented
context to be inconsistent, even if a different witness cut is chosen.
The existential proof is essential here. -/
theorem necessary {Γ : Context 8} {c p : Form 14}
    (choose : Proof Γ (hide 8 6 c)) (bad : Proof [] (.neg p))
    (projection : Proof (c :: Top.raised Γ 6) p) :
    Proof Γ (.neg (.eq (.num 0) (.num 0))) := by
  have h := Top.mapHidden 6 choose projection
  apply I.consequence
  intro M _ _ ρ ctx _
  have existsP := soundCtx h ρ ctx
  simp only [hide,sat_ex] at existsP
  obtain ⟨k,l,t,v,w,e,hp⟩ := existsP
  have no := soundCtx bad (ext e (ext w (ext v (ext t (ext l (ext k ρ))))))
    (by simp [SatCtx])
  exact no hp

theorem liftInconsistent (h : Proof R (.neg (.eq (.num 0) (.num 0)))) (p : Form 14) :
    Proof Δ p := by
  have f : Proof Δ (.neg (.eq (.num 0) (.num 0))) :=
    (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk h)))))).more P
  exact .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (f.more _)

theorem orderIff : Proof Δ (Top.ordered a) ↔ Proof R (.neg (.eq (.num 0) (.num 0))) :=
  ⟨necessary t01 LT3.noOrder,fun h => liftInconsistent h _⟩

#check necessary
#check orderIff
#print axioms orderIff
#print axioms t01
#print axioms t02
#print axioms t03
#print axioms t05
#print axioms t12
#print axioms noLeft
#print axioms noRight
#print axioms noBeyond
end LTF.LT1

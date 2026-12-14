import LTF.RULES.OnePointScheme
import LTF.RULES.OnePointRefinedBounds

/-! The same direct and Horn scheme tickets with the refined literal
bound. Only their original embedding template is used. -/
namespace LTF.RULES.OnePoint.RefinedScheme
open LTF.A.Model LTF.B.HeadCheck
open LTF.F.Internal (skip)
variable {M : Type} [Ops M] [IsPA M]

open LTF.I.Translate.Internal

private def packCode (name a b : M) :=
  unary 2 (bin 4 name (bin 3 a (unary 2 b)))

private theorem packLarge (name a : M) :
    le RefinedBounds.limit (packCode name a (num B.embedding.body.code)) :=
  le_trans RefinedBounds.embeddingLarge (le_of_lt
    (lt_trans (Bounds.unaryChild 2 _)
      (lt_trans (Bounds.rightChild 3 _ _)
        (lt_trans (Bounds.rightChild 4 _ _) (Bounds.unaryChild 2 _)))))

private theorem ordinaryLarge (eta : Fin 13 → M)
    (issued : sat eta L1.Back.ordinary) : le RefinedBounds.limit (eta 3) := by
  rw [L1.Back.ordinary,sat_and] at issued
  change eta 5 = eta 2 ∧ eta 3 = packCode (num 0) (eta 1)
    (num B.embedding.body.code) at issued
  rw [issued.2]
  exact packLarge _ _

private def even (x : M) :=
  packCode (num 1) x (num (B.succAt 1 0).code)
private def odd (x : M) :=
  packCode (num 0) x (num (B.succAt 0 1).code)

private theorem extraLarge (eta : Fin 13 → M)
    (issued : sat eta L1.Back.extra) : le RefinedBounds.limit (eta 3) := by
  rw [L1.Back.extra,sat_and] at issued
  change eta 5 = add (S (eta 2)) (num 2) ∧
    eta 3 = packCode (num 0) (even (odd (even (eta 0))))
      (num B.embedding.body.code) at issued
  rw [issued.2]
  exact packLarge _ _

theorem ticketLarge (rho : Fin 10 → M)
    (choice : sat rho L1.Back.ticketCases) : le RefinedBounds.limit (rho 0) := by
  rw [L1.Back.ticketCases,sat_ex] at choice
  obtain ⟨k,hk⟩ := choice
  obtain ⟨x,hx⟩ := (sat_ex ..).mp hk
  obtain ⟨y,hy⟩ := (sat_ex ..).mp hx
  let eta := ext y (ext x (ext k rho))
  have parts : sat eta L1.Back.ticketAt ∧
      sat eta (.imp (.neg L1.Back.ordinary) L1.Back.extra) := (sat_and ..).mp hy
  by_cases base : sat eta L1.Back.ordinary
  · exact ordinaryLarge eta base
  · exact extraLarge eta (parts.2 base)

/-- Only the original checked row and its exact wire shape occur. -/
theorem accepted (rho : Fin 10 → M) {a tail : M}
    (shape : rho 3 = row a (one 0 (one 8 (rho 2))) tail)
    (checked : sat rho L1.Back.checked) : a = rho 0 ∧ le RefinedBounds.limit (rho 0) := by
  rw [L1.Back.checked,skip,sat_sub,skip,sat_sub,B.prfAt,satUnion,satUnion] at checked
  rcases checked with direct | horn | splice
  · have run : sat rho L1.Back.direct := by
      rw [L1.Back.direct,skip,sat_sub,skip,sat_sub]
      exact direct
    rw [L1.Back.direct,skip,sat_sub,skip,sat_sub,L1.ZFStep.directLane,satGraph,valPair]
      at run
    change Runs (B.Raw.raw B.Raw.wf (B.Raw.ax B.embedding))
      (pair (rho 3) (rho 0)) (num 1) at run
    rw [shape] at run
    obtain ⟨same,origin⟩ := LD.scanAxiom run
    exact ⟨same,RefinedBounds.instanceLarge (Scheme.raw origin)⟩
  · have fired : sat rho L1.Back.horn := by
      rw [L1.Back.horn,skip,sat_sub,skip,sat_sub]
      exact horn
    obtain ⟨same,issued⟩ := LD.hornHead rho a tail shape fired
    exact ⟨same,ticketLarge rho issued⟩
  · exact (L1.ZFStep.noSplice _ a (one 8 (rho 2)) tail shape splice).elim

#print axioms ticketLarge
#print axioms accepted
end LTF.RULES.OnePoint.RefinedScheme

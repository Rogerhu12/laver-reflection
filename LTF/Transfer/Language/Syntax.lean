import LTF.Transfer.Language.Check

/-! An arithmetic formation tape. Its rows contain just the sort,
the number of available variables and the input tree. The two bound
sorts have different premises, so a term cannot stand for a formula. -/
namespace LTF.Transfer.Language
open LaverReflection

def termRule : Rule := fun H r => row₂ r 0 fun h t =>
  eitherF (someF fun i => both (eqn t (node 0 i (N 0))) (less i h))
    (eitherF (eqn t zeroCode)
      (eitherF (someF fun u => both (eqn t (succCode u)) (H 0 [h,u]))
        (two fun u v => both (H 0 [h,u]) (both (H 0 [h,v])
          (eitherF (eqn t (node 3 u v))
            (eitherF (eqn t (node 4 u v)) (eqn t (node 5 u v))))))))

def formRule : Rule := fun H r => row₂ r 1 fun h p =>
  let binary := fun (u v : T) (k : Nat) =>
    eitherF (eqn p (node k u v)) (eqn p (node (k+1) u v))
  eitherF (eqn p (node 10 (N 0) (N 0)))
    (eitherF
      (two fun u v => eitherF (both (H 0 [h,u]) (both (H 0 [h,v]) (binary u v 6)))
        (eitherF (both (H 1 [h,u]) (both (H 1 [h,v]) (binary u v 8)))
          (both (H 0 [h,u]) (both (H 1 [inc h,v]) (binary u v 11)))))
      (someF fun u => both (H 1 [inc h,u]) (binary (N 0) u 13)))

def formation : Rule := fun H r => eitherF (termRule H r) (formRule H r)
def legal (p : T) : F := trace formation 1 [N 0,p]
end LTF.Transfer.Language

namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model hiding slot
open LTF.Transfer.Language
open LaverReflection hiding Prior node
open TransferSlots
variable {M : Type} [Ops M]

def TermInput (P : M → Prop) (h t : M) :=
  (∃ i, t = A.Model.node 0 i (num 0) ∧ lt i h) ∨
  t = A.Model.node 1 (num 0) (num 0) ∨
  (∃ u, t = A.Model.node 2 u (num 0) ∧ values P 0 [h,u]) ∨
  ∃ u v, values P 0 [h,u] ∧ values P 0 [h,v] ∧
    (t = A.Model.node 3 u v ∨ t = A.Model.node 4 u v ∨ t = A.Model.node 5 u v)

def FormInput (P : M → Prop) (h p : M) :=
  p = A.Model.node 10 (num 0) (num 0) ∨
  (∃ u v,
    (values P 0 [h,u] ∧ values P 0 [h,v] ∧
      (p = A.Model.node 6 u v ∨ p = A.Model.node 7 u v)) ∨
    (values P 1 [h,u] ∧ values P 1 [h,v] ∧
      (p = A.Model.node 8 u v ∨ p = A.Model.node 9 u v)) ∨
    (values P 0 [h,u] ∧ values P 1 [S h,v] ∧
      (p = A.Model.node 11 u v ∨ p = A.Model.node 12 u v))) ∨
  (∃ u, values P 1 [S h,u] ∧
    (p = A.Model.node 13 (num 0) u ∨ p = A.Model.node 14 (num 0) u))

def Input (P : M → Prop) (r : M) :=
  (∃ h t, r = H.pack 0 [h,t] ∧ TermInput P h t) ∨
  (∃ h p, r = H.pack 1 [h,p] ∧ FormInput P h p)

theorem inputRow (e : Fin 8 → M) :
    Meets e (formation earlier (slot 7)) ↔
      Input (Sequence.Seen (e 4) (e 2) (e 1)) (e 0) := by
  simp only [formation,termRule,formRule,row₂,LaverReflection.two,earlier,someLt,digit,
    zeroCode,succCode,m_ex,m_and,m_or,m_eq,m_lt,v_tag,List.map_cons,List.map_nil,
    v_node,v_num,v_inc]
  rfl

theorem inputTape (ρ : Fin 2 → M) {t : T} (ht : Sequence.Stable 2 t) :
    Sequence.E ρ (someF fun d => tape formation d t) ↔
      Sequence.Prov Input (Sequence.V ρ t) := by
  rw [Sequence.e_tape ρ ht]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    refine ⟨b,l,c,⟨hb,hc,?_⟩,last⟩
    intro i hi
    obtain ⟨r,v,st⟩ := rows i hi
    exact ⟨r,v,(inputRow (Sequence.stack (ext d ρ) b l c i r)).mp st⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    refine ⟨pair b (pair l c),b,l,c,rfl,hb,hc,last,?_⟩
    intro i hi
    obtain ⟨r,v,st⟩ := rows i hi
    exact ⟨r,v,(inputRow (Sequence.stack (ext (pair b (pair l c)) ρ) b l c i r)).mpr st⟩

def WellTerm (t h : M) := Sequence.Prov Input (H.pack 0 [h,t])
def WellForm (p h : M) := Sequence.Prov Input (H.pack 1 [h,p])

theorem legalAt (p q : M) :
    Sequence.E (ext q (ext p Fin.elim0)) (legal (slot 0)) ↔ WellForm p (num 0) := by
  have hn : Sequence.Stable 2 (N 0) := ⟨by intros; rfl⟩
  have ht : Sequence.Stable 2 (tag 1 [N 0,slot 0]) :=
    Sequence.stable_tag _ (Sequence.st_more hn (Sequence.st_more
      (Sequence.stable_slot (by decide : 0 < 2)) Sequence.st_nil))
  exact inputTape (ext q (ext p Fin.elim0)) ht

#print axioms legalAt
end LTF.B.FromTape.Translate.Language

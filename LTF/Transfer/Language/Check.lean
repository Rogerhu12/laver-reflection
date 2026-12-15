import LTF.Transfer.Translation
import LTF.Transfer.Compose

/-! The full arithmetic translation uses all rows for terms and
bounded matrices, plus rows for arbitrary quantifiers at any depth.
Keep the old compressed existential block as a separate alternative. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection hiding Prior node
open TransferSlots
variable {M : Type} [Ops M]

def earlier : LaverReflection.Prior := fun k xs =>
  someLt (slot 6) fun j => digit (slot 3) (slot 5) j (tag k xs)

def values (P : M → Prop) : Prior M := fun k xs => P (H.pack k xs)
def Gate (P : M → Prop) (r : M) :=
  (∃ h t z f, r = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧ ValRow (values P) h t z f) ∨
  (∃ h p f, r = H.pack 1 [h,p,f] ∧ MatRow (values P) h p f) ∨
  (∃ h p f, r = H.pack 1 [h,p,f] ∧ ∃ u g, values P 1 [S h,u,g] ∧
    ((p = A.Model.node 13 (num 0) u ∧ f = Source.allS h (Source.impS (Graph.natZ h (S h)) g)) ∨
      (p = A.Model.node 14 (num 0) u ∧ f = Graph.binder h g)))

theorem read_value (e : Fin 8 → M) :
    Meets e (valueRule earlier (slot 7)) ↔
      ∃ h t z f, V e (slot 7) = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧
        ValRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h t z f := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, earlier, someLt, digit, m_ex, m_and,
    m_or, m_no, m_eq, m_lt, LaverReflection.zeroCode, LaverReflection.succCode, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_and, v_ex,
    v_empty, v_succ, v_add, v_mul, v_pow] <;> rfl

theorem read_matrix (e : Fin 8 → M) :
    Meets e (matrixRule earlier (slot 7)) ↔
      ∃ h p f, V e (slot 7) = H.pack 1 [h,p,f] ∧
        MatRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h p f := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, earlier, someLt, digit, m_ex,
    m_and, m_or, m_eq, m_lt, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_natural] <;> rfl

theorem checkRow (e : Fin 8 → M) :
    Meets e (Transfer.arRule earlier (slot 7)) ↔
      Gate (Sequence.Seen (e 4) (e 2) (e 1)) (e 0) := by
  rw [Transfer.arRule,m_or,m_or,read_value,read_matrix]
  simp only [Transfer.arBinder,row₃,three,LaverReflection.two,earlier,someLt,digit,
    m_ex,m_and,m_or,m_eq,v_tag,List.map_cons,List.map_nil,v_node,v_num,v_inc,v_all,
    v_imp,v_natural,v_ex,v_and]
  rfl

theorem checkTape (ρ : Fin 2 → M) {t : T} (ht : Sequence.Stable 2 t) :
    Sequence.E ρ (someF fun d => tape Transfer.arRule d t) ↔
      Sequence.Prov Gate (Sequence.V ρ t) := by
  rw [Sequence.e_tape ρ ht]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    refine ⟨b,l,c,⟨hb,hc,?_⟩,last⟩
    intro i hi
    obtain ⟨r,v,st⟩ := rows i hi
    exact ⟨r,v,(checkRow (Sequence.stack (ext d ρ) b l c i r)).mp st⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    let d := pair b (pair l c)
    refine ⟨d,b,l,c,rfl,hb,hc,last,?_⟩
    intro i hi
    obtain ⟨r,v,st⟩ := rows i hi
    exact ⟨r,v,(checkRow (Sequence.stack (ext d ρ) b l c i r)).mpr st⟩

theorem gateDef : Definable (Sequence.Prov (Gate (M := M))) := by
  let p := someF fun d => tape Transfer.arRule d (slot 1)
  let put := fun e : Fin 1 → M => ext (e 0) (ext (num 0) Fin.elim0)
  have d : DP (fun e : Fin 1 → M => Sequence.E (put e) p) := by
    apply Cutoff.dp_sat (p 2) put
    intro i
    match i with
    | 0 => exact dt_var 0
    | 1 => exact dt_const _
  have eq : (fun e : Fin 1 → M => Sequence.E (put e) p) =
      (fun e => Sequence.Prov Gate (e 0)) := by
    funext e
    exact propext (checkTape (put e) (Sequence.stable_slot (by decide : 1 < 2)))
  rw [eq] at d
  exact d

def Answer (h p q : M) := Sequence.Prov Gate (H.pack 1 [h,p,q])

theorem direct {p q : M} (h : Answer (num 0) p q) : Transfer.Graph p q := by
  let ρ := ext q (ext p Fin.elim0)
  change Meets ρ (Transfer.arGraph (slot 0) (slot 1))
  rw [Transfer.arGraph,m_or]
  left
  have hn : Sequence.Stable 2 (N 0) := ⟨by intros; rfl⟩
  have ht : Sequence.Stable 2 (tag 1 [N 0,slot 0,slot 1]) :=
    Sequence.stable_tag _ (Sequence.st_more hn (Sequence.st_more
      (Sequence.stable_slot (by decide : 0 < 2))
      (Sequence.st_more (Sequence.stable_slot (by decide : 1 < 2)) Sequence.st_nil)))
  exact (checkTape ρ ht).mpr h

#print axioms gateDef
#print axioms direct
end LTF.B.FromTape.Translate.Language

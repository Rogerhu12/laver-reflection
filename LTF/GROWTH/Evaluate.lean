import LTF.GROWTH.Target
import LTF.H.WriteTruth

/-! From a successful bounded evaluation to the literal last tape row.
Taking a prefix preserves the entire earlier reference relation, including
the negative tests on bounded quantifiers. -/
namespace LTF.GROWTH
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (V E e_eq e_lt e_and e_or e_some e_each e_imp
  e_tape stack prior stable_tag stable_slot st_more st_nil Stable Read widen)
open LaverReflection hiding node
variable {M : Type} [Ops M] {n : Nat}

private theorem e_iff (e : Fin n → M) (p q : F) :
    E e (iffF p q) ↔ (E e p ↔ E e q) := sat_iff ..

private theorem evalAt (e : Fin 8 → M) :
    E e (evalRule (prior (slot 3) (slot 5) (slot 6)) (slot 7)) ↔
      H.EvalStep (H.Seen (e 4) (e 2) (e 1)) (e 0) := by
  simp only [evalRule,dropRule,termEval,boundedEval,bitValue,row₂,row₃,lookup,prior,
    two,three,four,someLt,everyLt,digit,e_some,e_and,e_or,e_eq,e_lt,e_each,e_imp,e_iff]
  rfl

def MatrixTrace (p z : M) :=
  ∃ B c i, lt (num 1) B ∧ H.Run B c (S i) ∧ H.Digit B c i (H.pack 2 [z,p,num 1])

variable [IsPA M] {B c l z p : M}

theorem matrixValue_iff (p z : M) :
    sat (ext z (ext p Fin.elim0)) matrixValue ↔ MatrixTrace p z := by
  let e := ext z (ext p Fin.elim0)
  let t := tag 2 [slot 1,slot 0,N 1]
  have sn : Stable 2 (N 1) := ⟨by intros; rfl⟩
  have st : Stable 2 t :=
    stable_tag _ (st_more (stable_slot (by decide : 1 < 2))
      (st_more (stable_slot (by decide : 0 < 2)) (st_more sn st_nil)))
  refine (e_tape e st evalRule).trans ?_
  constructor
  · rintro ⟨d,b,j,u,_,hb,hu,⟨i,_,rfl,rd⟩,rows⟩
    refine ⟨b,u,i,hb,⟨hu,?_⟩,rd⟩
    intro k hk
    obtain ⟨r,hr,step⟩ := rows k hk
    exact ⟨r,hr,(evalAt (stack (ext d e) b (S i) u k r)).mp step⟩
  · rintro ⟨b,u,i,hb,⟨hu,rows⟩,rd⟩
    let d := pair b (pair (S i) u)
    refine ⟨d,b,S i,u,rfl,hb,hu,⟨i,lt_succ_self _,rfl,rd⟩,?_⟩
    intro k hk
    obtain ⟨r,hr,step⟩ := rows k hk
    exact ⟨r,hr,(evalAt (stack (ext d e) b (S i) u k r)).mpr step⟩

theorem takeTrace (run : H.Run B c l) (base : lt (num 1) B)
    (seen : H.Seen B c l 2 [z,p,num 1]) : MatrixTrace p z := by
  obtain ⟨i,hi,d⟩ := seen
  have sub := succ_le_of_lt hi
  have available : ∀ j, lt j (S i) → ∃ r, Read B c j r := by
    intro j hj
    obtain ⟨r,rd,_⟩ := run.2 j (lt_of_lt_of_le hj sub)
    exact ⟨r,rd⟩
  obtain ⟨u,hu,copy⟩ := widen base (le_refl B) available
  refine ⟨B,u,i,base,⟨hu,?_⟩,copy i (lt_succ_self _) _ d⟩
  intro j hj
  obtain ⟨r,rd,step⟩ := run.2 j (lt_of_lt_of_le hj sub)
  refine ⟨r,copy j hj r rd,?_⟩
  have eq : H.Seen B u j = H.Seen B c j := by
    funext k xs
    apply propext
    constructor
    · rintro ⟨a,ha,ra⟩
      have before := lt_trans ha hj
      obtain ⟨v,dv⟩ := available a before
      have same := H.digit_unique ra (copy a before v dv)
      exact ⟨a,ha,same.symm ▸ dv⟩
    · rintro ⟨a,ha,ra⟩
      exact ⟨a,ha,copy a (lt_trans ha hj) _ ra⟩
  rw [eq]
  exact step

theorem traceOfHolds (h : Holds p z) : MatrixTrace p z := by
  obtain ⟨D,hp,hz,all⟩ := h
  obtain ⟨s,u,ls,lu,acc⟩ := has_table D
  obtain ⟨hs,ht⟩ := all s ls u lu acc.closed
  obtain ⟨b,fit,_⟩ := H.room p z D hz
  obtain ⟨c,i,run,full⟩ := H.saturate fit.base
  exact takeTrace run fit.base
    (full.matrix run fit acc hp hz hs (v := num 1) ⟨.inr rfl,iff_of_true rfl ht⟩)

theorem evalOfHolds (e : Fin n → M) (p a x y : T)
    (h : Holds (V e p) (pair (V e y) (pair (V e x) (V e a)))) :
    E e (evaluated p a x y) :=
  (atPair_iff matrixValue e p (cons y (cons x a))).mpr
    ((matrixValue_iff ..).mpr (traceOfHolds h))

#print axioms matrixValue_iff
#print axioms traceOfHolds
end LTF.GROWTH

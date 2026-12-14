import LTF.TOP3.FiberStep

/-! T3-R. Exactly the low digits of an internal integer and their
behaviour under the power-of-two projections used by D. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


def Rem (i x u : M) := lt u (pow (num 2) i) ∧ ∃ q, x = add u (mul (pow (num 2) i) q)

theorem remainder (i x : M) : ∃ u, Rem i x u := by
  let d : Term 2 := two (.var 1)
  let p := Form.lt (.num 0) d
  have k : Proof [] (.imp p (.ex (.and (.lt (.var 0) d.lift)
      (D.Internal.Step.residue d.lift (.var 0 : Term 2).lift (.var 0))))) :=
    .intro (D.Internal.Exact.representative (.here p []) (.var 0))
  have f := sound k (ext x (ext i Fin.elim0)) (two_pow_pos i)
  simp only [sat_ex,sat_and,D.Internal.Step.residue,sat,val_lift] at f
  exact f

theorem Rem.unique (h : Rem i x u) (g : Rem i x v) : u = v := by
  obtain ⟨b,q,e⟩ := h
  obtain ⟨k,r,f⟩ := g
  exact (E.Coded.PAQuery.split_unique b k (e.symm.trans f)).1

theorem Rem.below (h : Rem i x u) : le u x := by
  obtain ⟨_,q,e⟩ := h
  rw [e]
  exact le_add_right _ _

theorem Rem.trans (h : Rem j x u) (g : Rem i u v) (k : le i j) : Rem i x v := by
  obtain ⟨_,q,rfl⟩ := h
  obtain ⟨m,r,rfl⟩ := g
  refine ⟨m,?_⟩
  rcases k with l|rfl
  · obtain ⟨b,e⟩ := lt_iff_add.mp l
    exact ⟨add r (mul (pow (num 2) (S b)) q), by rw [e,pow_add,add_assoc,mul_add,mul_assoc]⟩
  · exact ⟨add r q,by rw [add_assoc,mul_add]⟩

private theorem oddBlock (i q r : M) :
    add (pair i q) r = add (add (pow (num 2) i) r) (mul (pow (num 2) (S i)) q) := by
  rw [pair,mul_succ,← mul_assoc,pow_succ,add_assoc,add_comm]

theorem Rem.digit (h : Rem (S i) x u) : bit x i ↔ le (pow (num 2) i) u := by
  constructor
  · rintro ⟨q,_,r,b,e⟩
    have w : Rem (S i) x (add (pow (num 2) i) r) :=
      ⟨by rw [two_pow_succ]; exact add_lt_add_left b _,q,e.trans (oddBlock i q r)⟩
    rw [h.unique w]
    exact le_add_right _ _
  intro m
  obtain ⟨b,q,e⟩ := h
  have d : ∃ r, u = add (pow (num 2) i) r := by
    rcases m with l|eq
    · obtain ⟨r,t⟩ := lt_iff_add.mp l
      exact ⟨S r,t⟩
    · exact ⟨num 0,eq.symm.trans (add_zero _).symm⟩
  obtain ⟨r,rfl⟩ := d
  have br : lt r (pow (num 2) i) := by
    rw [two_pow_succ] at b
    apply Classical.byContradiction
    intro hn
    exact not_lt_of_le (add_le_add_left (le_of_not_lt hn) _) b
  refine ⟨q,lt_succ.mpr ?_,r,br,e.trans (oddBlock i q r).symm⟩
  rw [e]
  exact le_trans (le_mul_of_pos_left (two_pow_pos _) _) (le_add_left _ _)

theorem Rem.keeps (h : Rem j x u) (l : lt i j) : bit x i ↔ bit u i := by
  obtain ⟨v,f⟩ := remainder (S i) u
  exact (h.trans f (succ_le_of_lt l)).digit.trans f.digit.symm

theorem digitBound (l : lt x (pow (num 2) (S i))) : bit x i ↔ le (pow (num 2) i) x :=
  Rem.digit ⟨l,num 0,by rw [mul_zero,add_zero]⟩

#print axioms Rem.keeps
#print axioms digitBound
end LTF.TOP3.Trial.Binary

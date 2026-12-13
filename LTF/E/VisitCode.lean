import LTF.E.VisitEdge

/-! An arithmetic formula for a two-prefix visit. The old row and
parameters play no part in this geometric check. The row of the visit
is free; the paired columns and the path are local witnesses. -/
namespace LTF.E.Coded

open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (var num)
open Laver.Certificate (digit pack)
open LTF.D.Internal

set_option maxRecDepth 4096

variable {n : Nat}

def hitsF (s M w A C : Term n) (r : Nat) : Form n :=
  below (num (r+1)) (hitF s.lift M.lift w.lift A.lift C.lift (var 0))

theorem hits_eval (ρ : Env n) (s M w A C : Term n) (r : Nat)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hw : w.eval ρ < 2^s.eval ρ) :
    (hitsF s M w A C r).eval ρ ↔
      ∀ i, i ≤ r → act (s.eval ρ) (w.eval ρ) (digit (s.eval ρ) (A.eval ρ) i) =
        digit (s.eval ρ) (C.eval ρ) i := by
  rw [hitsF,below_eval]
  apply forall_congr'
  intro i
  have a := hit_eval (push i ρ) s.lift M.lift w.lift A.lift C.lift (var 0)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hw)
  simp only [Term.eval_lift] at a
  rw [a]
  exact imp_congr (Nat.lt_succ_iff) Iff.rfl

theorem head_eval (ρ : Env n) (s M A U : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    (hitsF s M (num 0) A U 1).eval ρ ↔
      ∀ i, i ≤ 1 → digit (s.eval ρ) (A.eval ρ) i = digit (s.eval ρ) (U.eval ρ) i := by
  rw [hits_eval _ _ _ _ _ _ _ hs hm (Nat.two_pow_pos _)]
  apply forall_congr'
  intro i
  change (_ → act _ 0 _ = _) ↔ _
  rw [act_zero (Nat.le_of_lt (digit_lt hs _ _))]

def visitRowF (s H M B c w : Term n) : Form n :=
  .and (.lt w (two s)) (.and (fixesF s M w c)
    (withDigit s B H (fixesF s.lift M.lift w.lift (Laver.Arith.next (var 0)))))

theorem visitRow_eval (ρ : Env n) (s H M B c w : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : c.eval ρ ≤ s.eval ρ) :
    (visitRowF s H M B c w).eval ρ ↔
      Row (s.eval ρ) (digit (s.eval ρ) (B.eval ρ) (H.eval ρ)+1) (w.eval ρ) ∧
      Fix (s.eval ρ) (w.eval ρ) (c.eval ρ) := by
  rw [visitRowF,Form.eval_and,Form.eval_and,withDigit_eval _ _ _ _ _ hs]
  let x := digit (s.eval ρ) (B.eval ρ) (H.eval ρ)
  have small (hw : w.eval ρ < 2^s.eval ρ) :=
    fixes_eval (push x ρ) s.lift M.lift w.lift (Laver.Arith.next (var 0))
      (by simpa only [Term.eval_lift] using hs)
      (by simpa only [Term.eval_lift] using hm)
      (by simpa only [Term.eval_lift] using hw)
      (by rw [Term.eval_lift]; exact digit_lt hs (B.eval ρ) (H.eval ρ))
  simp only [Term.eval_lift] at small
  constructor
  · rintro ⟨hw,hf,hb⟩
    exact ⟨⟨hw,(small hw).mp hb⟩,(fixes_eval ρ s M w c hs hm hw hc).mp hf⟩
  · rintro ⟨hw,hf⟩
    exact ⟨hw.small,(fixes_eval ρ s M w c hs hm hw.small hc).mpr hf,(small hw.small).mpr hw.fix⟩

def visitBody (s H M B O PO U w A C X : Term n) : Form n :=
  .and (stepF H s M B A) (.and (stepF H s M A C)
    (.and (pathF s H M C U X) (.and (hitsF s M w O A 5)
      (.and (hitsF s M w PO C 5) (hitsF s M (num 0) A U 1)))))

def visitF (s H M B O PO c U w : Term n) : Form n :=
  .and (visitRowF s H M B c w)
    (.ex (.ex (.ex (visitBody s.lift.lift.lift H.lift.lift.lift M.lift.lift.lift
      B.lift.lift.lift O.lift.lift.lift PO.lift.lift.lift U.lift.lift.lift
      w.lift.lift.lift (var 2) (var 1) (var 0)))))

def visitSource (s O PO c : Nat) : Source Unit :=
  ⟨digit s O,digit s PO,0,(),c⟩

def visitData (s H B O PO c U w A C X : Nat) : Prop :=
  Visit s H 5 144 (digit s B) (visitSource s O PO c) (digit s U)
    w (digit s A) (digit s C) (block s H X)

theorem visitData_eval (ρ : Env n) (s H M B O PO c U w A C X : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : c.eval ρ ≤ s.eval ρ) :
    ((visitRowF s H M B c w).eval ρ ∧ (visitBody s H M B O PO U w A C X).eval ρ) ↔
      visitData (s.eval ρ) (H.eval ρ) (B.eval ρ) (O.eval ρ) (PO.eval ρ) (c.eval ρ)
        (U.eval ρ) (w.eval ρ) (A.eval ρ) (C.eval ρ) (X.eval ρ) := by
  rw [visitRow_eval _ _ _ _ _ _ _ hs hm hc]
  unfold visitData
  by_cases hw : w.eval ρ < 2^s.eval ρ
  · have path := path_eval ρ s H M C U X hs hm
    dsimp only at path
    rw [visitBody,Form.eval_and,Form.eval_and,Form.eval_and,Form.eval_and,Form.eval_and,
      step_eval _ _ _ _ _ _ hs hm,step_eval _ _ _ _ _ _ hs hm,
      path,hits_eval _ _ _ _ _ _ _ hs hm hw,
      hits_eval _ _ _ _ _ _ _ hs hm hw,head_eval _ _ _ _ _ hs hm]
    constructor
    · rintro ⟨⟨row,fix⟩,base,old,⟨skip,edges,last⟩,left,right,head⟩
      exact ⟨row,fix,base,old,skip,edges,last,left,right,head⟩
    · intro a
      exact ⟨⟨a.row,a.fix⟩,a.base,a.old,⟨a.skip,a.edges,a.last⟩,a.left,a.right,a.head⟩
  · exact ⟨fun a => False.elim (hw a.1.1.small),fun a => False.elim (hw a.row.small)⟩

theorem visitPacked_eval (ρ : Env n) (s H M B O PO c U w : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : c.eval ρ ≤ s.eval ρ) :
    (visitF s H M B O PO c U w).eval ρ ↔ ∃ A C X,
      visitData (s.eval ρ) (H.eval ρ) (B.eval ρ) (O.eval ρ) (PO.eval ρ) (c.eval ρ)
        (U.eval ρ) (w.eval ρ) A C X := by
  have shiftAnd (P : Prop) (Q : Nat → Nat → Nat → Prop) :
      (P ∧ ∃ i j k, Q i j k) ↔ ∃ i j k, P ∧ Q i j k :=
    ⟨by rintro ⟨hp,i,j,k,hq⟩; exact ⟨i,j,k,hp,hq⟩,
     by rintro ⟨i,j,k,hp,hq⟩; exact ⟨hp,i,j,k,hq⟩⟩
  rw [visitF,Form.eval_and]
  simp only [Form.eval_ex]
  rw [shiftAnd]
  apply exists_congr
  intro a
  apply exists_congr
  intro u
  apply exists_congr
  intro z
  have h := visitData_eval (push z (push u (push a ρ)))
    s.lift.lift.lift H.lift.lift.lift M.lift.lift.lift B.lift.lift.lift
    O.lift.lift.lift PO.lift.lift.lift c.lift.lift.lift U.lift.lift.lift
    w.lift.lift.lift (var 2) (var 1) (var 0)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hc)
  rw [visitRow_eval _ _ _ _ _ _ _ hs hm hc]
  rw [visitRow_eval _ _ _ _ _ _ _ (by simpa only [Term.eval_lift] using hs)
      (by simpa only [Term.eval_lift] using hm) (by simpa only [Term.eval_lift] using hc)] at h
  simp only [Term.eval_lift] at h
  exact h

private theorem edge_agree {s H : Nat} {X Y U V : Col}
    (e : Edge s H X Y) (hx : ∀ i, i ≤ H → U i = X i) (hy : ∀ i, i ≤ H → V i = Y i) :
    Edge s H U V := by
  have good {D E : Col} (f : Good s H D) (h : ∀ i, i ≤ H → E i = D i) :
      Good s H E := by
    constructor
    · rw [h H (Nat.le_refl _)]; exact f.top
    · intro i j hi hj
      rw [h i (by omega),h j hj]; exact f.strict i j hi hj
  refine ⟨good e.src hx,good e.dst hy,?_,?_⟩
  · rw [hx H (Nat.le_refl _),hy 0 (Nat.zero_le _)]; exact e.sep
  · intro r hr
    obtain ⟨q,w⟩ := e.atPos r hr
    refine ⟨q,w.small,?_,?_,?_⟩
    · rw [hx 0 (Nat.zero_le _)]; exact w.fix
    · intro i hi; rw [hx i (by omega),hy i (by omega),w.agree i hi]
    · rw [hy r (by omega),hy (r+1) hr]; exact w.guard

/-- The modulus only changes entries never inspected by the visit. -/
def colCode (s H : Nat) (A : Col) := pack s (fun i => A i % s) (H+1)

theorem colCode_lt {s H : Nat} (hs : 0 < s) (A : Col) :
    colCode s H A < s^(H+1) :=
  Certificate.pack_lt hs _ _ (fun _ => Nat.mod_lt _ hs)

theorem colCode_read {s H : Nat} {A : Col} (hs : 0 < s) (g : Good s H A)
    (i : Nat) (hi : i ≤ H) : digit s (colCode s H A) i = A i := by
  rw [colCode,Certificate.pack_digit hs _ _ (fun _ => Nat.mod_lt _ hs) i
    (Nat.lt_succ_of_le hi),Nat.mod_eq_of_lt (g.lt hi)]

theorem packVisit {s H B O PO c U w : Nat} (hs : 0 < s) (hh : 6 ≤ H)
    {A C : Col} {S : Nat → Col}
    (v : Visit s H 5 144 (digit s B) (visitSource s O PO c) (digit s U) w A C S) :
    ∃ a c' X, visitData s H B O PO c U w a c' X := by
  let X := pack (s^(H+1)) (fun i => colCode s H (S i)) 145
  have eq (i : Nat) (hi : i ≤ 144) (j : Nat) (hj : j ≤ H) : block s H X i j = S i j := by
    have g : Good s H (S i) := by
      cases i with
      | zero => exact v.skip.dst
      | succ i => exact (v.edges i hi).dst
    unfold block X
    rw [Certificate.pack_digit (Nat.pow_pos hs) _ _ (fun _ => colCode_lt hs _)
      i (by omega)]
    exact colCode_read hs g j hj
  have ea := colCode_read hs v.old.src
  have ec := colCode_read hs v.old.dst
  refine ⟨colCode s H A,colCode s H C,X,v.row,v.fix,edge_agree v.base (fun _ _ => rfl) ea,
    edge_agree v.old ea ec,edge_agree v.skip ec (eq 0 (by decide)),?_,?_,?_,?_,?_⟩
  · intro i hi; exact edge_agree (v.edges i hi) (eq i (by omega)) (eq (i+1) hi)
  · rw [eq 144 (Nat.le_refl _) H (Nat.le_refl _)]; exact v.last
  · intro i hi; rw [ea i (by omega)]; exact v.left i hi
  · intro i hi; rw [ec i (by omega)]; exact v.right i hi
  · intro i hi; rw [ea i (by omega)]; exact v.head i hi

/-- Evaluation of the actual arithmetic formula in the natural numbers. -/
theorem visit_eval (ρ : Env n) (s H M B O PO c U w : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : c.eval ρ ≤ s.eval ρ) (hh : 6 ≤ H.eval ρ) :
    (visitF s H M B O PO c U w).eval ρ ↔ ∃ A C S,
      Visit (s.eval ρ) (H.eval ρ) 5 144 (digit (s.eval ρ) (B.eval ρ))
        (⟨digit (s.eval ρ) (O.eval ρ),digit (s.eval ρ) (PO.eval ρ),0,(),c.eval ρ⟩ : Source Unit)
        (digit (s.eval ρ) (U.eval ρ)) (w.eval ρ) A C S := by
  rw [visitPacked_eval _ _ _ _ _ _ _ _ _ _ hs hm hc]
  constructor
  · rintro ⟨a,c',X,v⟩
    exact ⟨digit _ a,digit _ c',block _ _ X,v⟩
  · rintro ⟨A,C,S,v⟩
    exact packVisit hs hh v

end LTF.E.Coded

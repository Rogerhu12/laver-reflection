import LTF.Endpoint.Remaining
import LTF.D.Allocate

/-! The free coordinates of a tagged G reading. In particular, changing
the candidate member does not change the visit test. The marker of the
row and the second entry of its cell play different roles. -/
namespace LTF.LW
open Laver.Arith
open LTF.A.Model
open LTF.G.UnitPA.Coded
open LTF.D.Internal (below readF fixesF fixBody two upTerm)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (edgeSub actionSub hitSub)
open LTF.D.Internal.Supply (adjacent column hide radix)

variable {M : Type} [Ops M] {n m : Nat}

private theorem subEdge (s H t u v : Term n) (σ : Laver.Arith.Sub n m) :
    (edgeF s H t u v).sub σ =
      edgeF (s.sub σ) (H.sub σ) (t.sub σ) (u.sub σ) (v.sub σ) := by
  simp only [edgeF, tests, List.foldr, Form.and, Form.ex, Form.sub, edgeSub,
    column, below, adjacent, readSub, Laver.Arith.next, Term.sub, upTerm] <;> rfl

private theorem subWalk (s H t b c d : Term n) (σ : Laver.Arith.Sub n m) :
    (walk s H t b c d).sub σ =
      walk (s.sub σ) (H.sub σ) (t.sub σ) (b.sub σ) (c.sub σ) (d.sub σ) := by
  simp only [walk, tests, List.foldr, Form.and, Form.ex, Form.sub, subEdge,
    below, adjacent, readSub, radix, Laver.Arith.next, Term.sub, upTerm] <;> rfl

private theorem subTest (s H t b u v l d w a c f : Term n) (σ : Laver.Arith.Sub n m) :
    (visitTest s H t b u v l d w a c f).sub σ =
      visitTest (s.sub σ) (H.sub σ) (t.sub σ) (b.sub σ) (u.sub σ) (v.sub σ)
        (l.sub σ) (d.sub σ) (w.sub σ) (a.sub σ) (c.sub σ) (f.sub σ) := by
  simp only [visitTest, tests, List.foldr, Form.and, Form.ex, Form.sub, subEdge,
    subWalk, readSub, fixesF, fixBody, below, actionSub, movedPrefix, hitSub,
    samePrefix, two, Laver.Arith.next, Term.sub, upTerm] <;> rfl

private def testForm : Form 12 :=
  visitTest (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
    (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)

private def testArgs (s H t b u v l d w a c f : Term n) : Laver.Arith.Sub 12 n :=
  ext f (ext c (ext a (ext w (ext d (ext l (ext v (ext u
    (ext b (ext t (ext H (ext s Fin.elim0)))))))))))

private theorem projectTest (σ : Fin n → M) (s H t b u v l d w a c f : Term n) :
    sat σ (visitTest s H t b u v l d w a c f) ↔
      sat (fun i => val σ (testArgs s H t b u v l d w a c f i)) testForm := by
  rw [← sat_sub, testForm, subTest]
  rfl

private def digitForm : Form 4 := readF (.var 3) (.var 2) (.var 1) (.var 0)

private theorem projectDigit (σ : Fin n → M) (s u i x : Term n) :
    sat σ (readF s u i x) ↔
      sat (ext (val σ x) (ext (val σ i) (ext (val σ u) (ext (val σ s) Fin.elim0)))) digitForm := by
  let τ : Laver.Arith.Sub 4 n := ext x (ext i (ext u (ext s Fin.elim0)))
  have e := sat_sub σ τ digitForm
  rw [digitForm,readSub] at e
  refine e.trans ?_
  apply Iff.of_eq
  apply congrArg (fun ρ => sat ρ digitForm)
  funext j
  match j with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  | ⟨k+4,h⟩ => omega

private theorem testsCons (σ : Fin n → M) (p : Form n) (ps : List (Form n)) :
    sat σ (tests (p :: ps)) ↔ sat σ p ∧ sat σ (tests ps) :=
  sat_and σ p (tests ps)

private def testSlots : Laver.Arith.Sub 12 28 :=
  testArgs (.var 14) (.var 13) (.var 12) (.var 11) (.var 8) (.var 7)
    (.var 4) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0)

private def Agree (k hole : Nat) (σ τ : Fin n → M) :=
  ∀ i : Fin n, i.val < k → i.val ≠ hole → σ i = τ i

omit [Ops M] in
private theorem keep {σ τ : Fin n → M} {k hole : Nat} (x : M)
    (h : Agree k hole σ τ) : Agree (k+1) (hole+1) (ext x σ) (ext x τ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun _ _ => rfl
  · intro hj ne
    exact h j (Nat.lt_of_succ_lt_succ hj) (fun e => ne (congrArg Nat.succ e))

omit [Ops M] in
private theorem omitCell {σ τ : Fin n → M} (x y : M)
    (h : Agree 9 9 σ τ) : Agree 10 0 (ext x σ) (ext y τ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun _ ne => (ne rfl).elim
  · intro hj _
    have b : j.val < 9 := Nat.lt_of_succ_lt_succ hj
    exact h j b (Nat.ne_of_lt b)

private theorem testSame (σ τ : Fin 28 → M)
    (eq : Agree 15 5 σ τ) :
    (fun i => val σ (testSlots i)) = (fun i => val τ (testSlots i)) := by
  funext i
  match i with
  | ⟨0,_⟩ => exact eq 0 (by decide) (by decide)
  | ⟨1,_⟩ => exact eq 1 (by decide) (by decide)
  | ⟨2,_⟩ => exact eq 2 (by decide) (by decide)
  | ⟨3,_⟩ => exact eq 3 (by decide) (by decide)
  | ⟨4,_⟩ => exact eq 6 (by decide) (by decide)
  | ⟨5,_⟩ => exact eq 4 (by decide) (by decide)
  | ⟨6,_⟩ => exact eq 7 (by decide) (by decide)
  | ⟨7,_⟩ => exact eq 8 (by decide) (by decide)
  | ⟨8,_⟩ => exact eq 11 (by decide) (by decide)
  | ⟨9,_⟩ => exact eq 12 (by decide) (by decide)
  | ⟨10,_⟩ => exact eq 13 (by decide) (by decide)
  | ⟨11,_⟩ => exact eq 14 (by decide) (by decide)
  | ⟨j+12,hj⟩ => omega

private def frame (s H t b p X u v T l w a C f : M) (e : Fin 13 → M) (x : M) : Fin 28 → M :=
  ext f (ext C (ext a (ext w (ext l (ext x (ext T (ext v (ext u (ext X
    (ext p (ext b (ext t (ext H (ext s e))))))))))))))

private theorem unchanged (s H t b p X u v T l w a C f : M) (σ τ : Fin 13 → M) (c d : M) :
    sat (fun i => val (frame s H t b p X u v T l w a C f σ c) (testSlots i)) testForm →
    sat (fun i => val (frame s H t b p X u v T l w a C f τ d) (testSlots i)) testForm := by
  let env := frame s H t b p X u v T l w a C f
  have start : Agree 0 0 σ τ := fun i h => (Nat.not_lt_zero i.val h).elim
  have spine := keep T (keep v (keep u (keep X (keep p (keep b (keep t (keep H (keep s start))))))))
  have same := testSame (env σ c) (env τ d)
    (keep f (keep C (keep a (keep w (keep l (omitCell c d spine))))))
  exact (congrArg (fun e => sat e testForm) same).mp

/-- A single visit keeps all twelve geometric inputs, including the
cut, the path code, and the column at the indicated answer time. -/
def address (cell trial u v p : M) :=
  pair cell (pair (num 0) (pair trial (pair u (pair v p))))

set_option maxRecDepth 4096 in
theorem visitData [IsPA M] (σ : Fin 13 → M) (h : sat σ visit) :
    ∃ c l u v p, σ 4 = address c (σ 8) u v p ∧ Gets c (num 1) l ∧
      ∀ (d : M), Gets d (num 1) l → ∀ τ : Fin 13 → M,
        τ 0 = σ 0 → τ 8 = σ 8 → τ 4 = address d (σ 8) u v p → sat τ visit := by
  simp only [visit, hide, sat_ex, testsCons, parameters, sat_read, projectDigit,
    projectTest] at h ⊢
  obtain ⟨s,H,t,b,p,X,u,v,T,c,l,w,a,C,f,params,eq,got,read,checked,_⟩ := h
  refine ⟨c,l,u,v,p,eq,got,?_⟩
  intro d hd τ time trial codeEq
  refine ⟨s,H,t,b,p,X,u,v,T,d,l,w,a,C,f,?_,?_,hd,?_,?_,Eq.refl _⟩
  · change Gets (τ 8) (num 0) s ∧ Gets (τ 8) (num 1) H ∧ Gets (τ 8) (num 2) t ∧
      Gets (τ 8) (num 3) b ∧ Gets (τ 8) (num 4) p ∧ Gets (τ 8) (num 5) X ∧ (num 0 : M) = num 0
    rw [trial]
    exact params
  · change τ 4 = address d (τ 8) u v p
    rw [trial]
    exact codeEq
  · change sat (ext T (ext (τ 0) (ext X (ext (pow s (S H)) Fin.elim0)))) digitForm
    rw [time]
    exact read
  · exact unchanged s H t b p X u v T l w a C f σ τ c d checked

end LTF.LW

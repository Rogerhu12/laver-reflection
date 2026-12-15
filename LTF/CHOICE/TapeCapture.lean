import LTF.CHOICE.TapeFresh
import LTF.DESCENT.Coincidence
import LTF.RULES.RawSubstAbsent

/-! The original capture test succeeds at a sufficiently high name.
No assumption on the external length of the code enters this argument. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.LA2.Checker (Safe Subst)
open LTF.B.HeadCheck
open LTF.RULES.RawAccess
open LTF.DESCENT.World (Occurs)

private theorem anyGraph (x y p : M) :
    ∃ d, RULES.RawFold.Graph safeStep (pair x y) p d := by
  obtain ⟨d,h⟩ := RULES.RawRun.total B.Raw.safe (pair x (pair y p))
  have id : Runs B.Raw.A.id (pair x (pair y p)) (pair x (pair y p)) := rfl
  have hp : Runs parameter (pair x (pair y p)) (pair x y) :=
    pack (head id) (head (tail id))
  rw [safeLayout] at h
  exact ⟨d,RULES.RawFold.Graph.fromRun hp (tail (tail id)) h⟩

private theorem yesOfBoth {a b : B.Raw.A} {e d : M} (l : Runs a e (num 1))
    (r : Runs b e (num 1)) (h : Runs (both a b) e d) : d = num 1 :=
  RULES.RawRun.unique (taggedYes 1 l h) r

theorem safeHigh (x : M) (w : WF p) (high : le p y) : Safe x y p := by
  let P := fun a => le a y → ∀ d, RULES.RawFold.Graph safeStep (pair x y) a d → d = num 1
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold le
      definable
    apply dp_all
    exact dp_imp (app₂ (RULES.RawFold.graphDef safeStep (pair x y)) (dt_var 1) (dt_var 0))
      (dp_eq (dt_var 0) (dt_const (num 1)))
  suffices P p by
    obtain ⟨d,h⟩ := anyGraph x y p
    have eq := this high d h
    subst d
    exact safeRun h
  apply DESCENT.onFormula P dp _ _ _ _ _ w
  · intro i j _ d g
    obtain ⟨_,_,u,v,_,_,_,_,t⟩ := g.node (atomNe 0 i j)
    exact runLit (mux0 (head (frameNode (pair x y) (eqCode i j) u v)) t)
  · intro i j _ d g
    obtain ⟨_,_,u,v,_,_,_,_,t⟩ := g.node (atomNe 1 i j)
    exact runLit (mux1 (head (frameNode (pair x y) (memCode i j) u v)) t)
  · intro i _ ih h d g
    obtain ⟨_,_,u,v,l,_,gu,_,t⟩ := g.node (negNe i)
    rw [RULES.RawRun.unique l (negLeft i)] at gu
    have eq := ih (le_trans (le_of_lt (child_lt i)) h) u gu
    have out := mux2 (head (frameNode (pair x y) (notCode i) u v)) t
    exact (RULES.RawRun.unique out (frameFirst (pair x y) (notCode i) u v)).trans eq
  · intro i j _ _ ih jh h d g
    obtain ⟨_,_,u,v,l,r,gu,gv,t⟩ := g.node (atomNe 3 i j)
    rw [RULES.RawRun.unique l (atomLeft 3 i j)] at gu
    rw [RULES.RawRun.unique r (atomRight 3 i j)] at gv
    have lu := ih (le_trans (le_of_lt (left_lt 3 i j)) h) u gu
    have rv := jh (le_trans (le_of_lt (right_lt 3 i j)) h) v gv
    subst u
    subst v
    have out := mux3 (head (frameNode (pair x y) (arrow i j) (num 1) (num 1))) t
    exact yesOfBoth (frameFirst _ _ _ _) (frameSecond _ _ _ _) out
  intro i j _ ih h d g
  obtain ⟨_,_,u,v,_,r,_,gv,t⟩ := g.node (atomNe 4 i j)
  rw [RULES.RawRun.unique r (atomRight 4 i j)] at gv
  have eq := ih (le_trans (le_of_lt (right_lt 4 i j)) h) v gv
  subst v
  have ne : i ≠ y := by
    intro e
    have low : lt i y := lt_of_lt_of_le (left_lt 4 i j) h
    rw [e] at low
    exact lt_irrefl _ low
  have rn := frameNode (pair x y) (universal i j) u (num 1)
  have ri := RULES.RawFold.leftFrom rn (atomLeft 4 i j)
  have out := mux4 (head rn) t
  rcases RULES.RawTree.branch ri (frameX x y _ _ _) out with ⟨_,yes⟩ | ⟨_,no⟩
  · exact runLit yes
  exact RULES.RawRun.unique (takeNo ri (frameY x y _ _ _) ne no) (frameSecond _ _ _ _)

theorem occursDef : Definable₂ (Occurs (M := M)) := by
  unfold Definable₂ Occurs
  exact app₂ (RULES.RawRec.runDef B.Raw.free)
    (dt_pair (dt_var 0) (dt_var 1)) (dt_const (num 1))

private theorem oldName (off : i ≠ y) (h : NameChange x y a b) (eq : i = b) : i = a := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact (off eq).elim
  exact eq

theorem oldOccurrence (w : WF p) (sub : Subst x y p q) (off : i ≠ y)
    (h : Occurs i q) : Occurs i p := by
  let P := fun a => ∀ b, Subst x y a b → Occurs i b → Occurs i a
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp (app₄ substDef (dt_const x) (dt_const y) (dt_var 1) (dt_var 0))
    exact dp_imp (app₂ occursDef (dt_const i) (dt_var 0)) (app₂ occursDef (dt_const i) (dt_var 1))
  suffices P p from this q sub h
  apply DESCENT.onFormula P dp _ _ _ _ _ w
  · intro a b d t g
    obtain ⟨m,n,l,r,rfl⟩ := substEq t
    exact freeEqIff.mpr ((freeEqIff.mp g).imp (oldName off l) (oldName off r))
  · intro a b d t g
    obtain ⟨m,n,l,r,rfl⟩ := substMem t
    exact freeMemIff.mpr ((freeMemIff.mp g).imp (oldName off l) (oldName off r))
  · intro a _ ih d t g
    obtain ⟨m,l,rfl⟩ := substNeg t
    exact freeNeg (ih m l (freeNegIff.mp g))
  · intro a b _ _ ih jh d t g
    obtain ⟨m,n,l,r,rfl⟩ := substImp t
    exact freeImpIff.mpr ((freeImpIff.mp g).imp (ih m l) (jh n r))
  intro a b _ ih d t g
  rcases substAll t with ⟨_,rfl⟩ | ⟨_,m,l,rfl⟩
  · exact g
  obtain ⟨ne,k⟩ := freeAllIff.mp g
  exact freeAll ne (ih m l k)

#print axioms safeHigh
#print axioms oldOccurrence
end LTF.CHOICE.Henkin

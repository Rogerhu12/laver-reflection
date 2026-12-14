import LTF.RULES.RawSubst

/-! Construction and preservation of the original internal formation
judgment, through the actual Raw.wf fold. -/
namespace LTF.RULES.RawTree
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (WF Subst)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]

theorem wfGraphAt {n y : M} (h : Runs B.Raw.wf n y) :
    RawFold.Graph wfFold (num 0) n y := by
  apply RawFold.Graph.fromRun
    (show Runs (.lit 0) n (num 0) from rfl) (show Runs B.Raw.A.id n n from rfl)
  rw [← wfLayout]
  exact h

private theorem wfSome (n : M) : ∃ y, RawFold.Graph wfFold (num 0) n y := by
  obtain ⟨y,h⟩ := RawRun.total B.Raw.wf n
  exact ⟨y,wfGraphAt h⟩

private theorem wfNode {n i j u v : M} (ne : n ≠ num 0)
    (hl : RawFold.Left n i) (hr : RawFold.Right n j)
    (gu : RawFold.Graph wfFold (num 0) i u)
    (gv : RawFold.Graph wfFold (num 0) j v)
    (run : Runs wfStep (pair n (pair u v)) (num 1)) : WF n := by
  apply wfRun
  refine RawFold.Graph.step ne hl hr gu gv ?_
  exact compose (tail (show Runs B.Raw.A.id (frame (num 0) n u v)
    (frame (num 0) n u v) from rfl)) run

private theorem yes {a b c d : B.Raw.A} {e u v z : M}
    (ha : Runs a e u) (hb : Runs b e v) (eq : u = v) (hc : Runs c e z) :
    Runs (.ite a b c d) e z :=
  ifIff.mpr ⟨u,ha,v,hb,.inl ⟨eq,hc⟩⟩
private theorem no {a b c d : B.Raw.A} {e u v z : M}
    (ha : Runs a e u) (hb : Runs b e v) (ne : u ≠ v) (hd : Runs d e z) :
    Runs (.ite a b c d) e z :=
  ifIff.mpr ⟨u,ha,v,hb,.inr ⟨ne,hd⟩⟩

private theorem tags {k l : Nat} {s t : M} (ne : k ≠ l) :
    pair (num k) s ≠ pair (num l) t :=
  fun h => ne (num_inj.mp (pair_inj h).1)

theorem wfEqIntro (i j : M) : WF (atom 0 i j) := by
  obtain ⟨u,gu⟩ := wfSome i
  obtain ⟨v,gv⟩ := wfSome j
  apply wfNode (atomNe 0 i j) (atomLeft 0 i j) (atomRight 0 i j) gu gv
  let e := pair (atom 0 i j) (pair u v)
  have hn : Runs B.Raw.A.id.hd e (atom 0 i j) :=
    head (show Runs B.Raw.A.id e e from rfl)
  have hi := RawFold.leftFrom hn (atomLeft 0 i j)
  have hj := RawFold.rightFrom hn (atomRight 0 i j)
  exact yes hn (two 0 hi hj) rfl (show Runs (.lit 1) e (num 1) from rfl)

theorem wfMemIntro (i j : M) : WF (atom 1 i j) := by
  obtain ⟨u,gu⟩ := wfSome i
  obtain ⟨v,gv⟩ := wfSome j
  apply wfNode (atomNe 1 i j) (atomLeft 1 i j) (atomRight 1 i j) gu gv
  let e := pair (atom 1 i j) (pair u v)
  have hn : Runs B.Raw.A.id.hd e (atom 1 i j) :=
    head (show Runs B.Raw.A.id e e from rfl)
  have hi := RawFold.leftFrom hn (atomLeft 1 i j)
  have hj := RawFold.rightFrom hn (atomRight 1 i j)
  exact no hn (two 0 hi hj) (tags (by decide))
    (yes hn (two 1 hi hj) rfl (show Runs (.lit 1) e (num 1) from rfl))

theorem wfNegIntro {i : M} (h : WF i) : WF (Choice.negCode i) := by
  apply wfNode (negNe i) (negLeft i) (negRight i) (wfGraph h)
    (RawFold.Graph.zero wfFold (num 0))
  let e := pair (Choice.negCode i) (pair (num 1) (num 0))
  have root : Runs B.Raw.A.id e e := rfl
  have hn : Runs B.Raw.A.id.hd e (Choice.negCode i) := head root
  have hi := RawFold.leftFrom hn (negLeft i)
  have hj := RawFold.rightFrom hn (negRight i)
  exact no hn (two 0 hi hj) (tags (by decide))
    (no hn (two 1 hi hj) (tags (by decide))
      (yes hn (one 2 hi) rfl (head (tail root))))

theorem wfImpIntro {i j : M} (h : WF i) (g : WF j) : WF (atom 3 i j) := by
  apply wfNode (atomNe 3 i j) (atomLeft 3 i j) (atomRight 3 i j) (wfGraph h) (wfGraph g)
  let e := pair (atom 3 i j) (pair (num 1) (num 1))
  have root : Runs B.Raw.A.id e e := rfl
  have hn : Runs B.Raw.A.id.hd e (atom 3 i j) := head root
  have hi := RawFold.leftFrom hn (atomLeft 3 i j)
  have hj := RawFold.rightFrom hn (atomRight 3 i j)
  have bothOne : Runs (both B.Raw.A.id.tl.hd B.Raw.A.id.tl.tl) e (num 1) :=
    yes (head (tail root)) (show Runs (.lit 1) e (num 1) from rfl) rfl (tail (tail root))
  exact no hn (two 0 hi hj) (tags (by decide))
    (no hn (two 1 hi hj) (tags (by decide))
      (no hn (one 2 hi) (tags (by decide))
        (yes hn (two 3 hi hj) rfl bothOne)))

theorem wfAllIntro (i : M) {j : M} (h : WF j) : WF (atom 4 i j) := by
  obtain ⟨u,gu⟩ := wfSome i
  apply wfNode (atomNe 4 i j) (atomLeft 4 i j) (atomRight 4 i j) gu (wfGraph h)
  let e := pair (atom 4 i j) (pair u (num 1))
  have root : Runs B.Raw.A.id e e := rfl
  have hn : Runs B.Raw.A.id.hd e (atom 4 i j) := head root
  have hi := RawFold.leftFrom hn (atomLeft 4 i j)
  have hj := RawFold.rightFrom hn (atomRight 4 i j)
  exact no hn (two 0 hi hj) (tags (by decide))
    (no hn (two 1 hi hj) (tags (by decide))
      (no hn (one 2 hi) (tags (by decide))
        (no hn (two 3 hi hj) (tags (by decide))
          (yes hn (two 4 hi hj) rfl (tail (tail root))))))

/-- Replacement preserves the actual raw formation judgment. Safety is
not needed for formation; it is used separately by RawTree.paired. -/
theorem substWF {x y a d : M} (wf : WF a) (sub : Subst x y a d) : WF d := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let ds := RawRec.runDef (M := M) B.Raw.subst
  let P := fun a => ∀ d, WF a → Subst x y a d → WF d
  have dp : Definable P := by
    unfold Definable P WF Subst
    repeat' first
      | apply app₂ dw
      | apply app₂ ds
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_imp
      | apply dp_all
  suffices P a from this d wf sub
  apply strong_induction_on a dp
  intro a ih d wf sub
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := wfCases wf
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := substEq sub
    exact wfEqIntro u v
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := substMem sub
    exact wfMemIntro u v
  · subst a
    obtain ⟨u,su,rfl⟩ := substNeg sub
    exact wfNegIntro (ih i (Choice.negSmall i) u wi su)
  · subst a
    obtain ⟨u,v,su,sv,rfl⟩ := substImp sub
    exact wfImpIntro (ih i (Choice.leftSmall 3 i j) u wi su)
      (ih j (Choice.rightSmall 3 i j) v wj sv)
  · subst a
    rcases substAll sub with ⟨_,rfl⟩ | ⟨_,u,su,rfl⟩
    · exact wf
    · exact wfAllIntro i (ih j (Choice.rightSmall 4 i j) u wj su)

#print axioms wfEqIntro
#print axioms wfAllIntro
#print axioms substWF
end LTF.RULES.RawTree

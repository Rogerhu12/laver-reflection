import LTF.B.FromTape.Fold
import LTF.B.FromTape.Syntax

/-! Transfer the independent tag-0 evidence to the graph of Raw.wf.
Only smaller *codes* are read from the stack. Source references can
have arbitrary distances in the digit tape. -/
namespace LTF.B.FromTape.WellFormed
open LTF.A.Model HeadCheck Scan
open LTF.B.FromTape.Syntax (Formed)
open Source (equal member impS allS negS)
variable {M : Type} [Ops M] {B c l n a b g h : M}

def Known (B c l n : M) : Prop := ∃ k, H.Seen B c l 0 [n,k]
def Good (n w : M) : Prop := Formed n → w = num 1

theorem good_def : Definable₂ (Good (M := M)) := by
  have df := Syntax.formed_def (M := M)
  unfold Good
  definable

private def left := Raw.A.id.hd.tl.hd
private def right := Raw.A.id.hd.tl.tl.hd
private def test (k : Nat) (yes no : Raw.A) :=
  Raw.A.ite Raw.A.id.hd (Raw.A.tag k [left,right]) yes no

/-- This program is definitionally the private step of Raw.wf. -/
private def stage : Raw.A :=
  let p := Raw.A.id.tl.hd
  let q := Raw.A.id.tl.tl
  test 0 (.lit 1) (test 1 (.lit 1)
    (.ite Raw.A.id.hd (.tag 2 [left]) p
      (test 3 (.ite p (.lit 1) q (.lit 0))
        (test 4 q (.lit 0)))))

private def arg (n g h : M) := pair n (pair g h)

variable [IsPA M]

private theorem skip {k j : Nat} {ys : List M} {p q : Raw.A} {w : M}
    (ne : j ≠ k) (ok : Runs q (arg (H.pack j ys) g h) w) :
    Runs (test k p q) (arg (H.pack j ys) g h) w := by
  obtain ⟨u,hu⟩ := total left (arg (H.pack j ys) g h)
  obtain ⟨v,hv⟩ := total right (arg (H.pack j ys) g h)
  refine ifNeg (hdRun (idRun _))
    (pairRun (litRun k _) (pairRun hu (pairRun hv (litRun 0 _)))) ?_ ok
  intro e
  exact ne (num_inj.mp (pair_inj e).1)

private theorem skipNeg {j : Nat} {ys : List M} {p q : Raw.A} {w : M}
    (ne : j ≠ 2) (ok : Runs q (arg (H.pack j ys) g h) w) :
    Runs (.ite Raw.A.id.hd (.tag 2 [left]) p q) (arg (H.pack j ys) g h) w := by
  obtain ⟨u,hu⟩ := total left (arg (H.pack j ys) g h)
  refine ifNeg (hdRun (idRun _)) (pairRun (litRun 2 _) (pairRun hu (litRun 0 _))) ?_ ok
  intro e
  exact ne (num_inj.mp (pair_inj e).1)

private theorem takeTest {k : Nat} {p q : Raw.A} {w : M}
    (ok : Runs p (arg (H.pack k [a,b]) g h) w) :
    Runs (test k p q) (arg (H.pack k [a,b]) g h) w := by
  have head := hdRun (idRun (pair (H.pack k [a,b]) (pair g h)))
  have kids := tlRun head
  exact ifPos head (pairRun (litRun k _) (pairRun (hdRun kids)
    (pairRun (hdRun (tlRun kids)) (litRun 0 _)))) ok

private theorem atomEq (a b g h : M) :
    Runs stage (arg (equal a b) g h) (num 1) :=
  takeTest (litRun 1 _)

private theorem atomMem (a b g h : M) :
    Runs stage (arg (member a b) g h) (num 1) :=
  skip (by decide : 1 ≠ 0) (takeTest (litRun 1 _))

private theorem unary (a h : M) : Runs stage (arg (negS a) (num 1) h) (num 1) := by
  unfold stage
  refine skip (by decide : 2 ≠ 0) (skip (by decide : 2 ≠ 1) ?_)
  have y := idRun (pair (negS a) (pair (num 1) h))
  exact ifPos (hdRun y) (pairRun (litRun 2 _)
    (pairRun (hdRun (tlRun (hdRun y))) (litRun 0 _))) (hdRun (tlRun y))

private theorem binary (a b : M) : Runs stage (arg (impS a b) (num 1) (num 1)) (num 1) := by
  unfold stage
  refine skip (by decide : 3 ≠ 0) (skip (by decide : 3 ≠ 1)
    (skipNeg (by decide : 3 ≠ 2) (takeTest ?_)))
  have z := tlRun (idRun (pair (impS a b) (pair (num 1) (num 1))))
  exact ifPos (hdRun z) (litRun 1 _) (tlRun z)

private theorem binder (a b g : M) : Runs stage (arg (allS a b) g (num 1)) (num 1) := by
  unfold stage
  refine skip (by decide : 4 ≠ 0) (skip (by decide : 4 ≠ 1)
    (skipNeg (by decide : 4 ≠ 2) (skip (by decide : 4 ≠ 3) (takeTest ?_))))
  exact tlRun (tlRun (idRun (pair (allS a b) (pair g (num 1)))))

theorem unfoldKnown (check : Source.Checked B c l) (hn : Known B c l n) :
    ∃ i k, lt i l ∧ Source.WF (H.Seen B c i) n k := by
  obtain ⟨k,i,hi,d⟩ := hn
  obtain ⟨r,dr,row⟩ := check i hi
  rw [H.digit_unique dr d] at row
  exact ⟨i,k,hi,row.wf⟩

theorem ofEarlier {i k : M} (hi : lt i l) (h : H.Seen B c i 0 [n,k]) :
    Known B c l n := by
  obtain ⟨j,hj,d⟩ := h
  exact ⟨k,j,lt_trans hj hi,d⟩

private theorem checkedStage (hn : Formed n) (fields : Fold.Fields n a b)
    (hg : Good a g) (hh : Good b h) :
    Runs stage (arg n g h) (num 1) := by
  rcases Syntax.unfolded hn with ⟨x,y,e⟩ | ⟨p,rfl,hp⟩ | ⟨p,q,rfl,hp,hq⟩ | ⟨x,p,rfl,hp⟩
  · rcases e with rfl | rfl
    · exact atomEq _ _ _ _
    · exact atomMem _ _ _ _
  · have eg : g = num 1 := hg (by rw [fields.1 _ _ _ rfl]; exact hp)
    rw [eg]
    exact unary _ _
  · have eg : g = num 1 := hg (by rw [fields.1 _ _ _ rfl]; exact hp)
    have eh : h = num 1 := hh (by rw [fields.2 _ _ _ _ rfl]; exact hq)
    rw [eg,eh]
    exact binary _ _
  · have eh : h = num 1 := hh (by rw [fields.2 _ _ _ _ rfl]; exact hp)
    rw [eh]
    exact binder _ _ _

private theorem algebra : Fold.Algebra stage (Good (M := M)) := by
  intro n a b _ fields g h hg hh
  by_cases e : Formed n
  · exact ⟨num 1,checkedStage e fields hg hh,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := total stage (arg n g h)
  exact ⟨w,hw,fun hn => (e hn).elim⟩

theorem fromForm (hn : Formed n) : Scan.WF n := by
  have base : Good (num 0 : M) (num 0) := fun hz => (Syntax.zero hz).elim
  obtain ⟨w,hw,good⟩ := Fold.evaluate good_def base algebra n
  rw [good hn] at hw
  exact hw

theorem transfer (check : Source.Checked B c l) (hn : Known B c l n) : Scan.WF n := by
  obtain ⟨k,hk⟩ := hn
  exact fromForm (Syntax.fromTape check hk)

end LTF.B.FromTape.WellFormed

import LTF.TOP2.BranchMergeFormula

/-!
# The exact five matrices for induction on matching

Each separation cuts the product of a transitive cover with
itself. The cover occupies slot 1, and slot 0 is the candidate
ordered pair.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B.ArithGraph (u u₂ fresh)
open LTF.G (MatchRow Reads Trim Scan)
variable {α : Type} {r : α → α → Prop}

abbrev Relation := (A : Type) → (A → A → Prop) → A → A → Prop

def scanTest {Q : Relation}
    (p : Describes 4 (fun A r v => Q A r (v 2) (v 3))) :
    Describes 2 (fun A r v => Scan r (Trim r (v 1) (Q A r)) (v 0)) := by
  unfold Scan Trim
  apply Describes.ex
  apply Describes.ex
  exact .both (.both (.mem 2 1) (.both (.mem 3 1) p)) (.pair 0 2 3)

private abbrev ScanCode (Q : Relation) :=
  Describes 2 (fun A r v => Scan r (Trim r (v 1) (Q A r)) (v 0))

private theorem payCode {Q : Relation} (D : ScanCode Q)
    (cut : B.Valid r (B.ZAx.sep D.code.body).form) : Test r (Q α r) :=
  fun t => D.slice cut (fun _ => t)

theorem paid {Q : Relation} (p : Describes 4 (fun A r v => Q A r (v 2) (v 3))) :
    ∀ cut : B.Valid r (B.ZAx.sep (scanTest (Q := Q) p).code.body).form,
      Test r (Q α r) :=
  @payCode α r Q (scanTest (Q := Q) p)

def view := scanTest (Q := fun _ r => MatchRow r (Same r))
  (pairTest (m := 4) (R := fun _ r _ => Same r) 2 3 (sameTest (m := 6)))

def flip := scanTest (Q := fun _ r x y => Same r y x) (sameTest 3 2)

def compBody : Describes 4 (fun _ r v => Composes r (v 2) (v 3)) := by
  unfold Composes
  apply Describes.both
  · exact sameTest 2 3
  apply Describes.all
  exact .imp (sameTest 3 4) (sameTest 2 4)

def comp := scanTest (Q := fun _ r => Composes r) compBody

def pathBody : Describes 4 (fun _ r v => NoPath r (v 2) (v 3)) := by
  unfold NoPath
  apply Describes.all
  exact .imp (.mem 4 3) (.neg (.mem 2 4))

def path := scanTest (Q := fun _ r => NoPath r) pathBody

def avoidBody : Describes 4 (fun _ r v => Avoids r (v 2) (v 3)) := by
  unfold Avoids
  apply Describes.all
  apply Describes.all
  exact .imp (.mem 4 2) (.imp (.mem 3 5) (.neg (sameTest 4 5)))

def avoid := scanTest (Q := fun _ r => Avoids r) avoidBody

def matrices := [view.code.body,flip.code.body,comp.code.body,path.code.body,avoid.code.body]

private theorem joinCuts
    (ok : B.Fm → Prop)
    (useCut : ∀ (Q : Relation) (D : ScanCode Q), ok D.code.body → Test r (Q α r))
    (V : ScanCode (fun _ r => MatchRow r (Same r)))
    (F : ScanCode (fun _ r x y => Same r y x))
    (C : ScanCode (fun _ r => Composes r))
    (P : ScanCode (fun _ r => NoPath r))
    (A : ScanCode (fun _ r => Avoids r))
    (rows : G.Rows r) (asymm : ∀ x y, r x y → ¬ r y x)
    (cut : ∀ p ∈ [V.code.body,F.code.body,C.code.body,P.code.body,A.code.body], ok p) :
    Base r :=
  ⟨rows,asymm,
    useCut (fun _ r => MatchRow r (Same r)) V (cut V.code.body (.head _)),
    useCut (fun _ r x y => Same r y x) F (cut F.code.body (.tail _ (.head _))),
    useCut (fun _ r => Composes r) C (cut C.code.body (.tail _ (.tail _ (.head _)))),
    useCut (fun _ r => NoPath r) P
      (cut P.code.body (.tail _ (.tail _ (.tail _ (.head _))))),
    useCut (fun _ r => Avoids r) A
      (cut A.code.body (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

theorem base (rows : G.Rows r) (asymm : ∀ x y, r x y → ¬ r y x)
    (cut : ∀ p ∈ matrices, B.Valid r (B.ZAx.sep p).form) : Base r :=
  @joinCuts α r (fun p => B.Valid r (B.ZAx.sep p).form) (fun Q => @payCode α r Q)
    view flip comp path avoid rows asymm cut

#print axioms base
end LTF.TOP2.Branch.Merge

import LTF.Transfer.Use

namespace LTF.Transfer
open LTF.A.Model hiding slot
open LaverReflection hiding node
open LTF.A.Model.Sequence (E V stack prior e_eq e_lt e_some e_each e_and e_imp e_or)

def SameRows (R : Rule) (n m : Nat) : Prop :=
  ∀ {M : Type} [Ops M] (e : Fin n → M) (f : Fin m → M) (b l c i r : M),
    E (stack e b l c i r) (R (prior (slot n) (slot (n+2)) (slot (n+3))) (slot (n+4))) ↔
    E (stack f b l c i r) (R (prior (slot m) (slot (m+2)) (slot (m+3))) (slot (m+4)))

theorem pairRows {R U : Rule} {n m : Nat} (a : SameRows R n m) (b : SameRows U n m) :
    SameRows (fun h r => eitherF (R h r) (U h r)) n m := by
  intro M _ e f B l c i r
  rw [e_or,e_or]
  exact or_congr (a e f B l c i r) (b e f B l c i r)

theorem tapeAligned {R : Rule} (same : SameRows R 5 3) :
    Aligned (fun d q => tape R d (tag 5 [q])) := by
  intro A _ b a d u q
  let e := entry b a d u q
  let f := ext d (ext q (ext (marker u) Fin.elim0))
  change E e (tape R (slot 2) (tag 5 [slot 4])) ↔ E f (tape R (slot 2) (tag 5 [slot 1]))
  simp only [tape, three, two, someLt, everyLt, e_some, e_each, e_imp, e_and]
  refine exists_congr fun B => exists_congr fun l => exists_congr fun c =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  refine exists_congr fun r => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact same e f B l c i r

private theorem translateRows : SameRows translationRule 6 4 := by
  apply pairRows
  · intro A _ e f B l c i r
    simp only [valueRule,row₄,four,three,two,prior,someLt,digit,e_some,e_and,e_or,e_eq,e_lt]
    rfl
  apply pairRows
  · intro A _ e f B l c i r
    simp only [matrixRule,row₃,four,three,two,prior,someLt,digit,e_some,e_and,e_or,e_eq,e_lt]
    rfl
  intro A _ e f B l c i r
  simp only [row₃,three,two,prior,someLt,digit,e_some,e_and,e_or,e_eq,e_lt]
  rfl

theorem translatedAligned : TranslateAligned := by
  intro A _ b a d u q
  let e := entry b a d u q
  let f := ext u (ext q (ext (marker u) Fin.elim0))
  change E e (translate (slot 3) (slot 4)) ↔ E f (translate (slot 2) (slot 1))
  simp only [translate,trace,tape, three,two,someLt,everyLt,e_some,e_each,e_imp,e_and]
  refine exists_congr fun t => exists_congr fun B => exists_congr fun l => exists_congr fun c =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  refine exists_congr fun r => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact translateRows (ext t e) (ext t f) B l c i r

theorem proofParts {R : Rule} (h : SameRows R 5 3) :
    SameRows (fun H r => eitherF (wfRule H r) (eitherF (absentRule H r)
      (eitherF (replaceRule H r) (eitherF (closureRule H r)
      (eitherF (numeralRule H r) (R H r)))))) 5 3 := by
  exact pairRows (by intro M _ e f b l c i r; exact Iff.rfl)
    (pairRows (by intro M _ e f b l c i r; exact Iff.rfl)
    (pairRows (by intro M _ e f b l c i r; exact Iff.rfl)
    (pairRows (by intro M _ e f b l c i r; exact Iff.rfl)
    (pairRows (by intro M _ e f b l c i r; exact Iff.rfl) h))))

theorem pureAligned : Aligned prfTE := by
  apply tapeAligned (R := proofRule)
  apply proofParts (R := theoremRow)
  intro A _ e f b l c i r
  simp only [theoremRow,e_some,e_and,e_or,e_eq]
  rfl

#print axioms translatedAligned
#print axioms pureAligned
end LTF.Transfer

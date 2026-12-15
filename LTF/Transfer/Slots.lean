import LTF.Transfer.Use
import LTF.Transfer.Translation

namespace LTF.Transfer
open LTF.A.Model hiding slot
open LaverReflection hiding node
open LTF.A.Model.Sequence (E V stack prior e_eq e_lt e_some e_each e_and e_imp e_or)

def SameRows (R : Rule) (n m : Nat) : Prop :=
  ∀ {M : Type} [Ops M] (e : Fin n → M) (f : Fin m → M) (b l c i r : M),
    E (stack e b l c i r) (R (prior (slot n) (slot (n+2)) (slot (n+3))) (slot (n+4))) ↔
    E (stack f b l c i r) (R (prior (slot m) (slot (m+2)) (slot (m+3))) (slot (m+4)))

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

open LTF.B.FromTape.Translate (translate_iff)
open LTF.B.FromTape.Translate.TransferSlots (atThree)

theorem translatedAligned : TranslateAligned := by
  intro A _ b a d u q
  exact (translate_iff (entry b a d u q)).trans
    (atThree (ext u (ext q (ext (marker u) Fin.elim0)))).symm

#print axioms translatedAligned
#print axioms tapeAligned
end LTF.Transfer

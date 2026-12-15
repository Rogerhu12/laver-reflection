import LTF.GROWTH.Witness.ArDecode
import LTF.HUGE.Decode
import LTF.Transfer.Use
import LTF.B.FromTape.Import

/-! The two input tapes. Keep the original arithmetic code and
set formula. The extra variable of the proof is existential, so
the three-slot proof reader applies without changing either code. -/
namespace LTF.B.FromTape.Translate.ArithmeticSlots
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection (N slot tag)
open LTF.A.Model.Sequence (E V e_tape e_or e_some e_and Stable stable_tag stable_slot st_more st_nil)
variable {M : Type} [Ops M] [IsPA M] {B c l a p q r f g d : M}

def Tape (B c l : M) :=
  ∀ i, lt i l → ∃ r, Digit B c i r ∧ Rule (Seen B c i) r

theorem tapeOf (h : Transfer.Graph (A.Model.node 13 (num 0) p) q) :
    ∃ B c l, Tape B c l ∧ Seen B c l 1 [num 0,A.Model.node 13 (num 0) p,q] := by
  let e := ext q (ext (A.Model.node 13 (num 0) p) Fin.elim0)
  change E e (Transfer.arGraph (slot 0) (slot 1)) at h
  rw [Transfer.arGraph,e_or] at h
  rcases h with h|h
  · have stable : Stable 2 (tag 1 [N 0,slot 0,slot 1]) :=
      stable_tag _ (st_more ⟨by intros; rfl⟩ (st_more (stable_slot (by decide : 0 < 2))
        (st_more (stable_slot (by decide : 1 < 2)) st_nil)))
    obtain ⟨d,b,l,c,_,_,_,⟨i,hi,_,endAt⟩,steps⟩ :=
      (e_tape e stable Transfer.arRule).mp h
    refine ⟨b,c,l,?_,i,hi,endAt⟩
    intro j hj
    obtain ⟨r,dig,ok⟩ := steps j hj
    exact ⟨r,dig,(read_rule (Sequence.stack (ext d e) b l c j r)).mp ok⟩
  · obtain ⟨u,v⟩ := (e_some ..).mp h
    have eq : A.Model.node 13 (num 0) p = A.Model.node 15 u (num 0) := ((e_and ..).mp v).1
    exact False.elim ((by decide : 13 ≠ 15) (A.Model.node_inj eq).1)

omit [IsPA M] in
theorem proofOf (h : Transfer.Proves LaverReflection.prfTE a q) :
    ∃ d, Source.Full d q := by
  let e := ext q (ext a Fin.elim0)
  have stable : Stable 2 (tag 5 [slot 1]) :=
    stable_tag _ (st_more (stable_slot (by decide : 1 < 2)) st_nil)
  have raw : E e (LaverReflection.someF fun d => LaverReflection.prfTE d (slot 1)) :=
    (e_some ..).mpr h
  obtain ⟨d,b,l,c,eq,base,bound,last,steps⟩ :=
    (e_tape e stable LaverReflection.proofRule).mp raw
  refine ⟨d,b,l,c,eq,base,bound,last,?_⟩
  intro j hj
  obtain ⟨r,dig,ok⟩ := steps j hj
  exact ⟨r,dig,(HUGE.Rows.decodesPure (Sequence.stack (ext d e) b l c j r)).mp ok⟩

theorem append (h : Transfer.Proves LaverReflection.prfTE a q)
    (wf : Syntax.Formed p) (link : Link q p) :
    ∃ e, I.References.Checked e p := by
  obtain ⟨d,ok⟩ := proofOf h
  let ρ := Transfer.entry (num 0) (num 0) d a q
  have raw := (Source.proof_iff ρ).mpr ok
  obtain ⟨u,hu,hq,_⟩ := retain Body.Witness.body ρ raw
  obtain ⟨v,hv,hp,keep⟩ := link u hu
  obtain ⟨e,_,pr⟩ := Scan.mp hv (WellFormed.fromForm wf) (keep _ hq) hp
  exact ⟨e,pr⟩

#print axioms tapeOf
#print axioms append
end LTF.B.FromTape.Translate.ArithmeticSlots

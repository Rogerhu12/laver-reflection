import LTF.TOP3.TrialRun
import LTF.H6.PieceTime

/-!
Seven arithmetic strands from the very same realization checked in
I.Trial. In particular the shifted last coordinate lies below the next
marker even at a nonstandard index. The proof reads the synchronized
first column digits and uses PA induction on the two path codes.
-/
namespace LTF.TOP3.Trial
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Act Digit HeadM sat_action sat_read sat_fixes sat_adjacent sat_below)
open LTF.D.Internal.Supply (slots trial5 trial4 trial3 trial pad chain moved radix)
variable {R : Type} [Ops R] {n : Nat}

private theorem chainAt [IsPA R] (ρ : Fin n → R) (len H s t a X : Term n)
    (h : sat ρ (chain len H s t a X)) (i : R) (hi : lt i (val ρ len)) :
    ∃ u v, HeadM (val ρ s) (val ρ H) (val ρ X) i u ∧
      HeadM (val ρ s) (val ρ H) (val ρ X) (S i) v ∧
      Act (val ρ s) (val ρ t) (val ρ a) u v := by
  rw [chain,sat_below] at h
  obtain ⟨b,c,hb,hc,q⟩ := (sat_adjacent ..).mp (h i hi)
  rw [moved,sat_and,sat_below] at q
  have tests := q.2
  simp only [radix,Laver.Arith.next,val_lift,val] at hb hc tests
  have hit := tests (num 0) (zero_lt_succ _)
  simp only [D.Internal.hitF,sat_ex,sat_and,sat_read,sat_action,val_lift,val,ext_zero] at hit
  obtain ⟨u,v,hu,hv,f⟩ := hit
  exact ⟨u,v,⟨b,hb,hu⟩,⟨c,hc,hv⟩,f⟩

structure Data (ρ : Fin 8 → R) where
  s : R
  H : R
  t : R
  B : R
  a : R
  X : R
  c : Fin 7 → R
  right : R
  source : ρ 3 = pack (ext s (ext H (ext t (ext B (ext a (ext X
    (ext (pack c) (ext right Fin.elim0))))))))
  track : Track s t a H X (S (ρ 4))
  location : ∃ v, HeadM s H X (num 0) v ∧ lt (c 6) v
  bound : ∀ i, le (c i) (c 6)
  live : lt (num 0) (c 0)
  gap : lt (c 0) (c 6)
  fixes : ∀ j, lt j (c 0) → Act s t a j j
  jumps : ∃ u, Act s t a (c 0) u ∧ lt (c 6) u

variable [IsPA R] {ρ : Fin 8 → R}

private theorem readFields (η : Fin 33 → R) (ok : sat η slots.checked)
    (code : η 31 = ρ 3) (count : η 32 = ρ 4) : Nonempty (Data ρ) := by
  have all := (sat_and ..).mp ok
  have common := (sat_and ..).mp all.1
  have facts := common.2
  simp only [D.Internal.Supply.Fields.facts,sat_and] at facts
  have cells := (sat_and ..).mp ((sat_and ..).mp all.2).2
  have left := ((sat_and ..).mp cells.1).1
  have sends := ((sat_and ..).mp cells.2).1
  have first := ((sat_and ..).mp cells.2).2
  have init := (sat_read ..).mp facts.2.2.1.2.2
  have d0 := (sat_read ..).mp ((sat_and ..).mp first).1
  have tab := (tableAt ..).mp facts.2.1
  have gt : lt (η 11) (η 9) := ((sat_and ..).mp ((sat_and ..).mp cells.1).2).2
  have jmp := (sat_and ..).mp sends
  have vals := (sat_and ..).mp ((sat_and ..).mp jmp.2).2
  have fix := (sat_fixes ..).mp vals.1
  have jump := (sat_action ..).mp ((sat_and ..).mp vals.2).1
  have t : Track (η 26) (η 25) (η 20) (η 27) (η 29) (S (ρ 4)) := by
    rw [← count]
    exact ⟨tab,jmp.1,chainAt η _ _ _ _ _ _ facts.2.2.2.2.2.2⟩
  simp only [D.Internal.Band.cellF,D.Internal.Band.inc,sat_and] at left
  have b : lt (η 21) (η 19) := left.1
  have a0 : lt (η 19) (η 16) := left.2.1
  have a1 : lt (η 16) (η 15) := left.2.2.1.1
  have a2 : lt (η 15) (η 14) := left.2.2.1.2.1
  have a3 : lt (η 14) (η 13) := left.2.2.1.2.2.1
  have a4 : lt (η 13) (η 12) := left.2.2.1.2.2.2.1
  have a5 : lt (η 12) (η 11) := left.2.2.1.2.2.2.2
  have b4 := lt_trans a4 a5
  have b3 := lt_trans a3 b4
  have b2 := lt_trans a2 b3
  have b1 := lt_trans a1 b2
  have b0 := lt_trans a0 b1
  let c : Fin 7 → R := ext (η 19) (ext (η 16) (ext (η 15) (ext (η 14)
    (ext (η 13) (ext (η 12) (ext (η 11) Fin.elim0))))))
  refine ⟨⟨η 26,η 27,η 25,η 28,η 20,η 29,c,val η slots.w.right.code,
    code.symm.trans common.1,t,⟨η 23,⟨η 24,init,d0⟩,left.2.2.2.1⟩,
    ?_,lt_of_le_of_lt (zero_le _) b,b0,fix,⟨η 9,jump,gt⟩⟩⟩
  intro i
  match i with
  | 0 => exact le_of_lt b0
  | 1 => exact le_of_lt b1
  | 2 => exact le_of_lt b2
  | 3 => exact le_of_lt b3
  | 4 => exact le_of_lt b4
  | 5 => exact le_of_lt a5
  | 6 => exact le_refl _

theorem readTrial (h : sat ρ I.Trial.atTriple.lift.lift.lift) : Nonempty (Data ρ) := by
  change sat ρ trial5.lift.lift.lift at h
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,
    trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub,trial] at h
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ h
  exact readFields η ok (e 0) (e 1)

/-- Instead of a choice of one cell per external numeral, these seven
words simultaneously reach every internal index through the last hop. -/
structure Chain (ρ : Fin 8 → R) extends Data ρ where
  d : Fin 7 → R
  start : ∀ i, Digit s (d i) (num 0) (c i)
  endAt : ∀ i, ∃ u, Digit s (d i) (S (ρ 4)) u
  steps : ∀ i, Moves s t a (d i) (S (ρ 4))

theorem Data.build (p : Data ρ) : Nonempty (Chain ρ) := by
  obtain ⟨v,hv,small⟩ := p.location
  have paths := fun i => p.track.run hv (lt_of_le_of_lt (p.bound i) small)
  let d := fun i => Classical.choose (paths i)
  have e (i) : ∃ y w, lt (d i) (pow p.s (S (S (ρ 4)))) ∧
      Digit p.s (d i) (num 0) (p.c i) ∧ Digit p.s (d i) (S (ρ 4)) y ∧
      Moves p.s p.t p.a (d i) (S (ρ 4)) ∧ HeadM p.s p.H p.X (S (ρ 4)) w ∧ lt y w :=
    Classical.choose_spec (paths i)
  refine ⟨⟨p,d,?_,?_,?_⟩⟩
  · intro i
    obtain ⟨_,_,_,a,_⟩ := e i
    exact a
  · intro i
    obtain ⟨y,_,_,_,a,_⟩ := e i
    exact ⟨y,a⟩
  · intro i
    obtain ⟨_,_,_,_,_,a,_⟩ := e i
    exact a

theorem selected (ctx : SatCtx ρ H6.Pieces.selected) : Nonempty (Chain ρ) :=
  (readTrial (soundCtx H6.Pieces.trial ρ ctx)).elim Data.build

#print axioms selected
end LTF.TOP3.Trial

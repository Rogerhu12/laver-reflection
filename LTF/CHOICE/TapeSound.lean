import LTF.CHOICE.TapeLogic
import LTF.CHOICE.TapeNumeral

/-! Soundness for a whole internal tape. The row predicate used in
strong induction does not mention the extra axiom set. -/
namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {A : M → Prop} {R : H.Prior M} {k : w.NumberOps}
variable {q d B c l j : M}

theorem Facts.zf (f : Facts w R) (ax : Axioms w A) (h : Source.ZF R q) :
    w.Valid q := by
  rcases h with h | ⟨p,t,st,sep | repl⟩
  · exact ax.fixed q h
  · exact f.closed _ _ _ sep (ax.separation t p (f.formed p t st))
  exact f.closed _ _ _ repl (ax.replacement t p (f.formed p t st))

theorem Facts.proved (f : Facts w R) (ax : Axioms w A) (inst : Instances w k d)
    (bound : ∀ i a, R 4 [i,num 0,a] → le i d) (h : Source.TheoremRow R q) :
    w.Valid q := by
  obtain ⟨⟨t,st⟩,rule⟩ := h
  rcases rule with log | zf | sch | ⟨a,left,right⟩ | ⟨i,a,old,rfl⟩
  · exact f.logical (f.formed q t st).1 log
  · exact f.zf ax zf
  · exact f.scheme inst bound sch
  · intro e
    exact (w.impAt a q e).mp (f.valid _ right e) (f.valid _ left e)
  exact w.gen i a (f.valid _ old)

theorem Facts.extra (f : Facts w R) (ax : Axioms w A) (inst : Instances w k d)
    (bound : ∀ i a, R 4 [i,num 0,a] → le i d)
    (h : Additional A R (H.pack 5 [q])) : w.Valid q := by
  rcases h with old | ⟨p,t,eq,hp,_⟩
  · exact f.proved ax inst bound old.proved
  have e : q = p := (pair_inj (pair_inj eq).2).1
  rw [e]
  exact ax.extra _ hp

private theorem auxiliary {i : Nat} {xs : List M} (ne : i ≠ 5)
    (h : Additional A R (H.pack i xs)) : Source.Step R (H.pack i xs) := by
  rcases h with old | ⟨_,_,eq,_,_⟩
  · exact old
  exact (ne (num_inj.mp (pair_inj eq).1)).elim

theorem numeralBound {i a : M} (low : lt B d) (seen : H.Seen B c j 4 [i,num 0,a]) :
    le i d := by
  obtain ⟨_,_,dig⟩ := seen
  have ltRow : lt i (H.pack 4 [i,num 0,a]) := by
    change lt i (pair (num 4) (pair i (pair (num 0) (pair a (num 0)))))
    exact lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  exact le_of_lt (lt_trans (lt_trans ltRow dig.1) low)

theorem Extended.facts (tape : Extended A B c l) (ax : Axioms w A)
    (inst : Instances w k d) (low : lt B d) : Facts w (H.Seen B c l) := by
  let P := fun j => le j l → Facts w (H.Seen B c j)
  suffices h : P l from h (le_refl _)
  apply strong_induction_on l (factsDef w B c l)
  intro j ih hj
  have prior (i : Nat) (xs : List M) (seen : H.Seen B c j i xs) :
      ∃ u, Facts w (H.Seen B c u) ∧ Additional A (H.Seen B c u) (H.pack i xs) := by
    obtain ⟨u,hu,dig⟩ := seen
    have ul := lt_of_lt_of_le hu hj
    obtain ⟨r,dr,rule⟩ := tape u ul
    have eq := H.digit_unique dr dig
    subst r
    exact ⟨u,ih u hu (le_of_lt ul),rule⟩
  constructor
  · intro p t seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.formation (auxiliary (by decide) r).wf
  · intro p x seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.absence (auxiliary (by decide) r).absent
  · intro p x y q seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.replacementRule (auxiliary (by decide) r).replace
  · intro p t q seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.closure (auxiliary (by decide) r).closure
  · intro m x p seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.numeral k (auxiliary (by decide) r).numeral
  · intro q seen
    obtain ⟨_,f,r⟩ := prior _ _ seen
    exact f.extra ax inst (fun _ _ seen => numeralBound low seen) r

theorem Proves.sound (tape : Proves A d q) (ax : Axioms w A) (inst : Instances w k d) :
    w.Valid q := by
  obtain ⟨B,l,c,rfl,h,last⟩ := tape
  exact (h.facts ax inst (fst_lt_pair B (pair l c))).valid q last

#print axioms Proves.sound
end LTF.CHOICE.Tape

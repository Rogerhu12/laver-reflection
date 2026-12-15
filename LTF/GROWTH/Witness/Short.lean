import LTF.GROWTH.Trial
import LTF.TOP3.OrbitTrial
import LTF.TOPJOIN.Pinned

/-! The lower path carried by the particular input. The induction
measuring its length quantifies over actual digits in the trial. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open Laver.Arith
open LTF.D.Internal.Supply (slots usable radix)
open LTF.E.Coded.PAQuery (sat_read sat_below sat_column)
variable {M : Type} [Ops M] [IsPA M] {s t h H r l X B x c : M} {T : Table s t}

theorem shortPath (T : Table s t) (hi : lt (num 0) r) (a : Trial.FitsAt s t r B c x) :
    ∃ W, Chain T (num 0) r x W ∧
      (∀ j, le j r → track s r W (num 0) j = read s B j) ∧
      ∀ i, le i x → lt (track s r W i r) c := by
  obtain ⟨W,z,d,base,cols,arrows⟩ := a
  refine ⟨W,⟨hi,?_,?_⟩,?_,?_⟩
  · intro i b
    obtain ⟨u,_,e,f,_⟩ := cols i b
    exact ⟨u,e,f,zero_le _⟩
  · intro i b
    obtain ⟨u,v,du,dv,a⟩ := arrows i b
    obtain ⟨u',_,eu,cu,_⟩ := cols i (le_of_lt b)
    obtain ⟨v',_,ev,cv,_⟩ := cols (S i) (succ_le_of_lt b)
    have du' := eu.unique du
    have dv' := ev.unique dv
    subst u'
    subst v'
    unfold track block
    rw [read_eq du,read_eq dv]
    have f := saved hi cu
    have g := saved hi cv
    exact (edgeAt (ext v (ext u (ext t (ext s (ext r Fin.elim0)))))
      (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
      T (makeFront cu f (zero_le _)) (makeFront cv g (zero_le _)) f g).mp a
  · intro i b
    obtain ⟨u,e,f⟩ := base i b
    unfold track block
    rw [read_eq d,read_eq e,read_eq f]
  · intro i b
    obtain ⟨u,v,e,_,f,g⟩ := cols i b
    unfold track block
    rw [read_eq e,read_eq f]
    exact g

theorem shortBound (a : Chain T h r x X) : le x (track s r X x r) := by
  let P (i : M) := le i x → ∀ u v, Digit (pow s (S r)) X i u → Digit s u r v → le i v
  have dp : Definable P := by
    unfold P Digit le
    definable
  have aux (i : M) (p : P i) (b : le i x) : le i (track s r X i r) :=
    p b _ _ (a.atIndex b).1 ((a.atIndex b).2.1 r (le_refl _))
  refine aux x ?_ (le_refl _)
  apply induction_on x dp
  · exact fun _ _ _ _ _ => zero_le _
  intro i ih b u v du dv
  have step := lt_of_lt_of_le (lt_succ_self i) b
  have gap := (a.next i step).before (le_refl _) (le_refl _)
  have z := succ_le_of_lt (lt_of_le_of_lt (aux _ ih (le_of_lt step)) gap)
  unfold track block at z
  rw [read_eq du,read_eq dv] at z
  exact z

theorem firstEdge {n : Nat} (ρ : Fin n → M) (l H s t B X : Term n)
    (T : Table (val ρ s) (val ρ t)) (hi : lt (num 0) (val ρ H))
    (base : ColumnM (val ρ H) (val ρ s) (val ρ B))
    (u : sat ρ (usable l H s t B X)) :
    Edge T (num 0) (val ρ H) (read (val ρ s) (val ρ B))
      (track (val ρ s) (val ρ H) (val ρ X) (num 0)) := by
  rw [usable,sat_below] at u
  obtain ⟨b,yes⟩ := (sat_ex ..).mp (u (num 0) (lt_succ.mpr (zero_le _)))
  obtain ⟨bl,rest⟩ := (sat_and ..).mp yes
  obtain ⟨good,edge⟩ := (sat_and ..).mp rest
  have db := (sat_read ..).mp bl
  have a := (sat_column ..).mp good
  have z := (satEdge ..).mp edge
  simp only [radix,Laver.Arith.next,val_lift,val,ext_zero] at db a z
  change Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) (num 0) b at db
  unfold track block
  rw [read_eq db]
  have f := saved hi base
  have g := saved hi a
  exact (decodeEdge T (makeFront base f (zero_le _)) (makeFront a g (zero_le _)) f g).mp z

structure Ramp (L : Series T h H l) (x : M) where
  r : M
  high : lt (num 3) r
  last : S r = H
  B : M → M
  anchor : lt (B H) h
  edge : Edge T (num 0) H B (L.col (num 0))
  W : M
  chain : Chain T (num 0) r x W
  first : ∀ j, le j r → track s r W (num 0) j = B j
  below : ∀ i, le i x → lt (track s r W i r) (L.col (num 0) (num 0))

theorem Ramp.input {L : Series T h H l} (R : Ramp L x) : lt x (L.col (num 0) (num 0)) :=
  lt_of_le_of_lt (shortBound R.chain) (R.below x (le_refl _))


#print axioms Ramp.input
end LTF.GROWTH.Witness

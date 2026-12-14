import LTF.TOP3.OrbitCopy
import LTF.TOP3.OrbitClosure
import LTF.TOP3.OrbitDef

/-! Construction of an internal two-sign table for all codes below
the proof bound. Its storage is provided by arithmetic comprehension,
without a change to the number of trial columns or their height. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l B v d n : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

private theorem storeRow (B v n : M) {U V : M → Prop} (dp : Definable U) (dn : Definable V) :
    ∃ w, Sync B w v n ∧ ∀ z, lt z B → (Pos w n z ↔ U z) ∧ (Neg w n z ↔ V z) := by
  let Q (i z : M) :=
    (i = pair n (num 0) → U z) ∧ (i = pair n (num 1) → V z) ∧
    (¬ i = pair n (num 0) → ¬ i = pair n (num 1) → mark v i z)
  have dq : Definable₂ Q := by
    unfold Definable₂ Q
    repeat' first
      | apply dp_mark
      | apply app₁ dp
      | apply app₁ dn
      | apply dp_eq
      | apply dp_not
      | apply dp_imp
      | apply dp_and
      | apply dt_var
      | apply dt_const
  let b := add (pair (S n) (num 2)) B
  obtain ⟨w,_,law⟩ := square dq b
  have spec (c j z : M) (l : le c n) (a : lt j (num 2)) (k : lt z B) :
      mark w (pair c j) z ↔ Q (pair c j) z :=
    law _ _ (lt_of_lt_of_le (pair_lt_pair (lt_succ.mpr l) a) (le_add_right ..))
      (lt_of_lt_of_le k (le_add_left ..))
  have one : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  refine ⟨w,?_,?_⟩
  · intro c hc z hz
    have same (j : M) (small : lt j (num 2)) : mark w (pair c j) z ↔ mark v (pair c j) z := by
      have no (q : M) : pair c j ≠ pair n q := by
        intro eq
        have k := (pair_inj eq).1
        rw [k] at hc
        exact lt_irrefl _ hc
      rw [spec c j z (le_of_lt hc) small hz]
      exact ⟨fun f => f.2.2 (no _) (no _),fun h =>
        ⟨fun k => (no _ k).elim,fun k => (no _ k).elim,fun _ _ => h⟩⟩
    exact ⟨same _ zero_lt_two,same _ one⟩
  intro z hz
  have ne : pair n (num 0) ≠ pair n (num 1) :=
    fun k => (show (0 : Nat) ≠ 1 by decide) (num_inj.mp (pair_inj k).2)
  unfold Pos Neg
  rw [spec n _ _ (le_refl _) zero_lt_two hz,spec n _ _ (le_refl _) one hz]
  exact ⟨⟨fun f => f.1 rfl,fun t => ⟨fun _ => t,fun k => (ne k).elim,
    fun k => (k rfl).elim⟩⟩,
    ⟨fun f => f.2.1 rfl,fun t => ⟨fun k => (ne k.symm).elim,fun _ => t,
      fun _ k => (k rfl).elim⟩⟩⟩

theorem Good.append (g : Good L e atom v n) (p : Env.Finite P B)
    (D : Addressed L e atom) (a : Atoms L P atom d) (h : lt d H) (k : lt n d) :
    ∃ w, Good L e atom w (S n) := by
  have m := affordable h k
  let r := depth n
  let U := ReadPos L e atom v n r
  have du : Definable U := app₄ D.readPos (dt_const v) (dt_const n) (dt_const r) (dt_var 0)
  have closed : Closed L P r U := g.next (lt_trans k h) (a n k) m
  obtain ⟨w,prior,bits⟩ := storeRow (radius l s B) v n du (D.denial du (S r))
  have sync (z) (ad : Admits L P r z) : Pos w n z ↔ U z := (bits z (ad.low p)).1
  refine ⟨w,?_⟩
  intro c hc
  rcases lt_succ.mp hc with old|rfl
  · exact (g c old).copy p prior old
  refine ⟨Closed.sync (fun w f => (sync w f).symm) closed,?_,?_⟩
  · intro z f
    exact (sync z f).trans (prior.read p (le_refl _) f).symm
  intro z f
  refine (bits z (f.low p)).2.trans ?_
  apply Denied.sync
  rintro w ⟨i,j,x,rfl,af⟩
  exact (sync _ ⟨i,j,x,rfl,af.cut (succ_le_of_lt m) (le_of_lt (lt_succ_self _))⟩).symm

theorem existsGood (p : Env.Finite P B) (D : Addressed L e atom)
    (a : Atoms L P atom d) (h : lt d H) : ∃ v, Good L e atom v d := by
  let K (n : M) := le n d → ∃ v, Good L e atom v n
  have dk : Definable K := by
    unfold Definable K
    apply dp_imp
    · unfold le
      exact dp_or (dp_lt (dt_var 0) (dt_const d)) (dp_eq (dt_var 0) (dt_const d))
    · apply dp_ex
      exact app₂ (R := Good L e atom) D.good (dt_var 0) (dt_var 1)
  suffices g : K d from g (le_refl _)
  apply induction_on d dk
  · exact fun _ => ⟨num 0,fun _ z => (not_lt_zero _ z).elim⟩
  intro n old b
  have l := lt_of_lt_of_le (lt_succ_self _) b
  obtain ⟨_,ok⟩ := old (le_of_lt l)
  exact ok.append p D a h l

#print axioms existsGood
end LTF.TOP3.Command

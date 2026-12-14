import LTF.DESCENT.ActualMatrix

/-! The only arithmetic comparison needed on the upper interpretation
is for one bounded matrix, fixed by the original block and parameters.
It is chosen before the display. The existing origin assembly is used
unchanged. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.TOP3
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {x t b c y j d f : M}

theorem ClosedInput.unique (a : ClosedInput ρ x t b c) (h : ClosedInput ρ y j d f) :
    t = j ∧ b = d ∧ c = f ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := pair_inj (a.source.symm.trans h.source)
  have eq := Inst.cert_unique a.cert h.cert
  exact ⟨rfl,rfl,eq,by rw [a.target,h.target,eq]⟩

def Focused (ρ : Fin 6 → M) (m s t c : M) :=
  ∃ (D : Offset.Display) (C : Offset.System D (ext m (ext s ρ))) (U : World M C.level.World),
    Prepared C U ∧ (Uses (ρ 3) m → TopTests C) ∧ U.MatrixAt t c

theorem Focused.atTrial {m s : M} (data : Focused ρ m s t c)
    (ctx : SatCtx ρ (Time.localCtx r.plan)) (a : ClosedInput ρ x t b c) : AtTrial ρ m s := by
  obtain ⟨D,C,U,ready,tests,matrix⟩ := data
  refine ⟨D,C,U,ready,tests,?_⟩
  intro y q g yes
  obtain ⟨j,d,f,h⟩ := g.split
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique h
  exact (h.reject (hostHere ctx) g matrix (num 0) yes).elim

def MatrixSupply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q m s x t b c : N), Need ρ z q →
    AtIndex (ρ 3) (cell z q) m s → ClosedInput ρ x t b c → Focused ρ m s t c

theorem MatrixSupply.offset (provision : MatrixSupply) : OffsetSupply := by
  intro N _ _ ρ z q m s need index
  have ctx : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => need.1 _ (.tail _ (.tail _ h))
  obtain ⟨x,a,g,_⟩ := acceptedOutput ρ ctx
  obtain ⟨t,b,c,h⟩ := g.split
  exact (provision N ρ z q m s x t b c need index h).atTrial ctx h


/-! The arithmetic tuple is internal in length. Collect numerical
representatives of just its occupied slots, without a range condition on
the other objects of the upper omega. -/
namespace World
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

def DigitAt (e i n : M) : Prop :=
  ∃ u, Diagonal.Lookup e (add i (num 3)) u ∧ w.Digit n u

theorem digitAtDef (e : M) : Definable₂ (w.DigitAt e) := by
  unfold Definable₂ DigitAt
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (dt_const _) (dt_add (dt_var _) (dt_const _)) (dt_var _)
  apply app₂ w.digitDef <;> apply dt_var

theorem digitAtEq (k : w.NumberOps) (e i n : M) :
    w.DigitAt e i n ↔ w.value e (add i (num 3)) = k.number n := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact (w.ofLookup hu).trans (k.value h).symm
  · intro eq
    obtain ⟨u,hu⟩ := Diagonal.existsLookup e (add i (num 3))
    obtain ⟨v,hv⟩ := k.total n
    have same : w.read u = w.read v :=
      (w.ofLookup hu).symm.trans (eq.trans (k.value hv))
    obtain ⟨a,b,st,h₀,h₁⟩ := hv
    exact ⟨u,hu,a,b,st,by simpa only [same] using h₀,by simpa only [same] using h₁⟩

theorem collectDigits {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.DigitAt e i n) :
    ∃ B, ∀ i, lt i t → ∃ n, lt n B ∧ w.DigitAt e i n := by
  let P := fun j => le j t → ∃ B, ∀ i, lt i j → ∃ n, lt n B ∧ w.DigitAt e i n
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold le
      definable
    apply dp_ex
    apply dp_all
    apply dp_imp
    · apply dp_lt <;> apply dt_var
    apply dp_ex
    apply dp_and
    · apply dp_lt <;> apply dt_var
    apply app₂ (w.digitAtDef e) <;> apply dt_var
  have start : P (num 0) := by
    intro _
    exact ⟨num 0,fun i hi => (not_lt_zero i hi).elim⟩
  have step (j : M) (ih : P j) : P (S j) := by
    intro small
    have jt := lt_of_lt_of_le (lt_succ_self j) small
    obtain ⟨B,old⟩ := ih (le_of_lt jt)
    obtain ⟨n,atJ⟩ := h j jt
    have hb : le B (add B n) := by
      have z := add_le_add_left (zero_le n) B
      rwa [add_zero] at z
    have hn : le n (add B n) := by
      have z := add_le_add_left (zero_le B) n
      rwa [add_zero,add_comm n B] at z
    refine ⟨S (add B n),?_⟩
    intro i hi
    rcases lt_succ.mp hi with prev | rfl
    · obtain ⟨v,hv,hd⟩ := old i prev
      exact ⟨v,lt_succ.mpr (le_trans (le_of_lt hv) hb),hd⟩
    · exact ⟨n,lt_succ.mpr hn,atJ⟩
  exact induction_on t dp start step (le_refl t)

theorem boundedDigits (k : w.NumberOps) (e t : M)
    (h : ∀ i, lt i t → ∃ n, w.value e (add i (num 3)) = k.number n) :
    ∃ B, ∀ i, lt i t → ∃ n, lt n B ∧ w.value e (add i (num 3)) = k.number n := by
  obtain ⟨B,hB⟩ := w.collectDigits (e := e) (t := t)
    (fun i hi => by
      obtain ⟨n,hn⟩ := h i hi
      exact ⟨n,(w.digitAtEq k e i n).mpr hn⟩)
  exact ⟨B,fun i hi => by
    obtain ⟨n,hn,atI⟩ := hB i hi
    exact ⟨n,hn,(w.digitAtEq k e i n).mp atI⟩⟩

#print axioms digitAtEq
#print axioms collectDigits
#print axioms boundedDigits

/-- The source assignment is newest-first. A source variable at index
i has level l precisely when l+(i+1)=t, as in I.Translate.terms.
The target environment is not replaced. -/
def PackedDigits (e t z : M) : Prop :=
  Drops z t (num 0) ∧ ∀ i l, add l (S i) = t →
    ∃ n, Gets z i n ∧ w.DigitAt e l n

theorem packDigits {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.DigitAt e i n) :
    ∃ z, w.PackedDigits e t z := by
  let P := fun j => le j t → ∃ z, w.PackedDigits e j z
  have dp : Definable P := by
    have d := w.digitAtDef e
    unfold P PackedDigits Gets Drops DropClosed mark bit pair S le
    definable
  have start : P (num 0) := by
    intro _
    refine ⟨num 0,drops_start _,?_⟩
    intro i l eq
    rw [add_succ] at eq
    exact (succ_ne_zero _ eq).elim
  have step (j : M) (ih : P j) : P (S j) := by
    intro small
    have jt := lt_of_lt_of_le (lt_succ_self j) small
    obtain ⟨z,drop,old⟩ := ih (le_of_lt jt)
    obtain ⟨n,atJ⟩ := h j jt
    refine ⟨pair n z,drops_next n drop,?_⟩
    intro i l eq
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [add_succ,add_zero] at eq
      have same := succ_inj eq
      subst l
      exact ⟨n,gets_first n z,atJ⟩
    · rw [add_succ] at eq
      obtain ⟨v,read,hd⟩ := old i l (succ_inj eq)
      exact ⟨v,gets_next n read,hd⟩
  exact induction_on t dp start step (le_refl t)

theorem PackedDigits.slot {e t z i l n : M} (h : w.PackedDigits e t z)
    (k : w.NumberOps) (level : add l (S i) = t) (read : Gets z i n) :
    w.value e (add l (num 3)) = k.number n := by
  obtain ⟨v,read',hd⟩ := h.2 i l level
  rw [gets_unique read read']
  exact (w.digitAtEq k e l v).mp hd

theorem packValues (k : w.NumberOps) {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.value e (add i (num 3)) = k.number n) :
    ∃ z, Drops z t (num 0) ∧ ∀ i l n, add l (S i) = t → Gets z i n →
      w.value e (add l (num 3)) = k.number n := by
  obtain ⟨z,hz⟩ := w.packDigits (e := e) (t := t)
    (fun i hi => by
      obtain ⟨n,hn⟩ := h i hi
      exact ⟨n,(w.digitAtEq k e i n).mpr hn⟩)
  exact ⟨z,hz.1,fun _ _ _ level read => PackedDigits.slot w hz k level read⟩

#print axioms packDigits
#print axioms PackedDigits.slot
#print axioms packValues

end World

end LTF.DESCENT

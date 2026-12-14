import LTF.EXPORT.LogicalFormation

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open scoped LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

theorem readyAbsentAtom {P : M → Prop} {k : Nat} {i j x : M}
    (kind : k = 0 ∨ k = 1) (hi : i ≠ x) (hj : j ≠ x) :
    Ready P (absentRow (atomCode k i j) x) := by
  constructor
  · intro ρ B l c t _
    unfold checkRow
    intro _ skip
    apply False.elim
    apply skip
    refine supply (atomCode k i j) ?_
    refine supply x ?_
    refine combine rfl ?_
    intro skip
    apply False.elim
    apply skip
    refine supply i ?_
    refine supply j ?_
    refine combine ?_ (combine hi hj)
    rcases kind with rfl | rfl
    · intro hn
      exact (hn rfl).elim
    · intro _
      rfl
  · intro a b h e
    have bad : (1 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyAbsentNot {P : M → Prop} {a x : M}
    (ha : P (absentRow a x)) : Ready P (absentRow (notCode a) x) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro _ skip
    apply False.elim
    apply skip
    refine supply (notCode a) ?_
    refine supply x ?_
    refine combine rfl ?_
    intro _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine combine rfl ?_
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v h e
    have bad : (1 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyAbsentArrow {P : M → Prop} {a b x : M}
    (ha : P (absentRow a x)) (hb : P (absentRow b x)) :
    Ready P (absentRow (arrow a b) x) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨u,hu,du⟩ := move _ ha
    obtain ⟨v,hv,dv⟩ := move _ hb
    unfold checkRow
    intro _ skip
    apply False.elim
    apply skip
    refine supply (arrow a b) ?_
    refine supply x ?_
    refine combine rfl ?_
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine supply b ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply u ?_
      refine combine hu ?_
      writeCertifiedDigit du
    · refine supply v ?_
      refine combine hv ?_
      writeCertifiedDigit dv
  · intro u v h e
    have bad : (1 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyAbsentAll {P : M → Prop} {i a x : M}
    (ha : i = x ∨ P (absentRow a x)) :
    Ready P (absentRow (universal i a) x) := by
  constructor
  · intro ρ B l c t move
    unfold checkRow
    intro _ skip
    apply False.elim
    apply skip
    refine supply (universal i a) ?_
    refine supply x ?_
    refine combine rfl ?_
    intro _ _ _
    refine supply i ?_
    refine supply a ?_
    refine combine rfl ?_
    rcases ha with e | ha
    · intro hn
      exact (hn e).elim
    · intro _
      obtain ⟨w,hw,dw⟩ := move _ ha
      refine supply w ?_
      refine combine hw ?_
      writeCertifiedDigit dw
  · intro u v h e
    have bad : (1 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem Absent.atom (k : Nat) (kind : k = 0 ∨ k = 1)
    {i j x : M} (hi : i ≠ x) (hj : j ≠ x) : Absent (atomCode k i j) x :=
  Certificate.start (readyAbsentAtom kind hi hj)

theorem Absent.equal {i j x : M} (hi : i ≠ x) (hj : j ≠ x) :
    Absent (eqCode i j) x := Absent.atom 0 (.inl rfl) hi hj

theorem Absent.member {i j x : M} (hi : i ≠ x) (hj : j ≠ x) :
    Absent (memCode i j) x := Absent.atom 1 (.inr rfl) hi hj

theorem Absent.not {a x : M} (ha : Absent a x) : Absent (notCode a) x :=
  ha.one (fun _ h => readyAbsentNot h)

theorem Absent.arrow {a b x : M} (ha : Absent a x) (hb : Absent b x) :
    Absent (arrow a b) x := ha.two hb (fun _ h k => readyAbsentArrow h k)

theorem Absent.all (i : M) {a x : M} (ha : Absent a x) :
    Absent (universal i a) x := ha.one (fun _ h => readyAbsentAll (.inr h))

theorem Absent.bound (i a : M) : Absent (universal i a) i :=
  Certificate.start (readyAbsentAll (.inl rfl))

theorem Absent.conj {a b x : M} (ha : Absent a x) (hb : Absent b x) :
    Absent (andCode a b) x := (ha.arrow hb.not).not

theorem Absent.exists (i : M) {a x : M} (ha : Absent a x) :
    Absent (notCode (universal i (notCode a))) x :=
  (Absent.all i ha.not).not

theorem Absent.exAnd (i : M) {a b x : M} (ha : Absent a x) (hb : Absent b x) :
    Absent (exAnd i a b) x := Absent.exists i (ha.conj hb)

end LTF.EXPORT.Logical

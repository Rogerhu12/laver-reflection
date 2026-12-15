import LTF.TOP3.RelativeDomain

/-! Names with an explicit support below the current height form a
new slot action. The support travels with the precomposed family. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

def Carrier (_ : Env.Finite P b) (u a : M) :=
  le u s ∧ ∃ U A, le h U ∧ lt U u ∧ Family P U A ∧ Code s b U a A

theorem carrierDef (p : Env.Finite P b) : Definable₂ (Carrier p) := by
  have eq : Carrier p = (fun u a => le u s ∧ ∃ U c, le h U ∧ lt U u ∧
      a = pair U c ∧ Env.Normal (pow (num 2) s) b c ∧ Family P U (Read s b c)) := by
    funext u a
    apply propext
    constructor
    · rintro ⟨l,U,_,m,k,f,c,e,n,rfl⟩
      exact ⟨l,U,c,m,k,e,n,f⟩
    rintro ⟨l,U,c,m,k,e,n,f⟩
    exact ⟨l,U,_,m,k,f,c,e,n,rfl⟩
  rw [eq]
  unfold Definable₂ le
  repeat' first
    | apply app₂ (familyDef p)
    | apply app₁ (Env.normalDef (pow (num 2) s) b)
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem unit (p : Env.Finite P b) (e : Carrier p u a) :
    push T h b (num 0) a = a := by
  obtain ⟨u',U,A,m,k,f,g⟩ := e
  have low := le_of_lt (lt_of_lt_of_le k u')
  have b := le_trans m low
  have t := f.transported p g (Row.zero T b)
  rw [T.atZero low,shiftZero f b low] at t
  exact t.unique g

private theorem congruent (p : Env.Finite P b) (e : Carrier p u a)
    (w : Row T h j) (r : Row T h k)
    (eq : ∀ i, lt i u → Through T i j k) :
    push T h b j a = push T h b k a := by
  obtain ⟨_,U,A,_,l,f,g⟩ := e
  have t := f.transported p g w
  rw [(eq _ l).top,shiftCongr f w r (eq _ l)] at t
  exact t.unique (f.transported p g r)

noncomputable def slots (p : Env.Finite P b) : Slots T h M where
  ok := Carrier p
  push := push T h b
  extend := by
    rintro _ _ _ ⟨_,U,A,hU,e,f,g⟩ l m
    exact ⟨le_of_lt m,U,A,hU,lt_of_lt_of_le e l,f,g⟩
  valid := by
    rintro u a j ⟨us,U,A,m,l,f,g⟩ r k
    have z := lt_of_le_of_lt (T.act_mono (le_of_lt l)) k
    exact ⟨le_of_lt k,_,_,le_trans m (T.act_ge (le_of_lt (lt_of_lt_of_le l us)) j),
      T.act_strict z l,f.shift r,f.transported p g r⟩
  unit := unit p
  mul := by
    rintro u a r q k ⟨_,U,A,_,_,f,g⟩ w v e _
    have b := (f.shift v).transported p (f.transported p g v) w
    rw [← e.action,shiftCompose f v w e] at b
    exact b.unique (f.transported p g (e.row w v))
  fixed := by
    intro u a j t r
    obtain ⟨U,_,m,l,_⟩ := t.2
    have v := le_trans m (le_of_lt l)
    have w : Row T h j := ⟨r.small,fun i e => r.fix i (lt_of_lt_of_le e v)⟩
    have eq (i : M) (e : lt i u) : Through T i j (num 0) :=
      Through.ofFixed ⟨r.small,fun a l => r.fix a (lt_of_le_of_lt (lt_succ.mp l) e)⟩
        (le_of_lt (lt_of_lt_of_le e t.1))
    exact (congruent p t w (Row.zero T (le_trans v t.1)) eq).trans (unit p t)

theorem localSlots (p : Env.Finite P b) : Local (slots p) :=
  ⟨fun e w r _ g => congruent p e w r (fun _ l => g.cut (le_of_lt l))⟩

theorem finite (p : Env.Finite P b) :
    Env.Finite (slots p) (pair s (Env.bound (pow (num 2) s) b)) := by
  refine ⟨?_,carrierDef p,pushDef T h b⟩
  rintro u a ⟨e,_,_,_,l,_,g⟩
  exact g.size (lt_of_lt_of_le l e)

theorem Family.package (p : Env.Finite P b) (f : Family P U A) (hu : le h U) (us : lt U s) :
    ∃ y, (slots p).ok (S U) y ∧ ∀ j x, Row T h j → lt (T.action j U) s →
      (mem p ((slots p).push j y) x ↔ A j x) := by
  obtain ⟨y,g⟩ := f.code p
  exact ⟨y,⟨succ_le_of_lt us,U,A,hu,lt_succ_self _,f,g⟩,fun _ _ w l => f.observed p g w l⟩

#print axioms Family.package
#print axioms finite
end LTF.TOP3.Command.Relative

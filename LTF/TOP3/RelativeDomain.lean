import LTF.TOP3.RelativePush

/-! All requirements on internally stored families, including closure
under arbitrary compositions of trial rows, are arithmetic. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

def Bounded (T : Table s t) (b : M) (P : Slots T h M) (U c : M) :=
  ∀ j x, Read s b c j x → Row T h j ∧
    ∃ u, ActionAt T j U u ∧ lt u s ∧ P.ok u x

def Respects (T : Table s t) (h b U c : M) :=
  ∀ j k x, Row T h j → Row T h k →
    (∀ i, le i U → ∃ u, ActionAt T j i u ∧ ActionAt T k i u) →
    Read s b c j x → Read s b c k x

def ClosedUnder (T : Table s t) (b : M) (P : Slots T h M) (U c : M) :=
  ∀ j q k x y u, ChainRow T h q j k → ActionAt T k U u → lt u s →
    P.push q x = y → Read s b c j x → Read s b c k y

theorem family_iff : Family P U (Read s b c) ↔
    Bounded T b P U c ∧ Respects T h b U c ∧ ClosedUnder T b P U c := by
  constructor
  · intro f
    refine ⟨?_,?_,?_⟩
    · intro j x a
      obtain ⟨r,l,m⟩ := f.small a
      exact ⟨r,_,⟨r.small,rfl⟩,l,m⟩
    · intro j k x r t g a
      apply f.congr r t _ a
      intro i e
      obtain ⟨_,⟨_,l⟩,_,m⟩ := g i e
      exact l.trans m.symm
    rintro j q k x _ _ ⟨r,t,w,g⟩ ⟨_,rfl⟩ m rfl a
    obtain ⟨d,e⟩ := compose T q j
    have z (i : M) : T.action d i = T.action k i := (e.action i).trans (g i).symm
    exact f.congr (e.row r t) w (fun i _ => z i)
      (f.move r e (by rw [z]; exact m) a)
  rintro ⟨l,e,v⟩
  refine ⟨Env.dpAt (dt_const _) (dt_var 0) (dt_var 1),?_,?_,?_⟩
  · intro j x a
    obtain ⟨r,_,⟨_,rfl⟩,m,p⟩ := l j x a
    exact ⟨r,m,p⟩
  · intro j k x r t z a
    exact e j k x r t (fun i h => ⟨_,⟨r.small,z i h⟩,t.small,rfl⟩) a
  intro j q k x r t m a
  exact v j q k x _ _ (chainRow r (l j x a).1 t) ⟨t.small,rfl⟩ m rfl a

private theorem boundedDef (p : Env.Finite P b) : Definable₂ (Bounded T b P) := by
  unfold Definable₂ Bounded Read
  repeat' first
    | apply Env.dpAt
    | apply dpRow
    | apply dpActionAt
    | apply app₂ p.dom
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem respectsDef (T : Table s t) (h b : M) :
    Definable₂ (Respects T h b) := by
  unfold Definable₂ Respects Read le
  repeat' first
    | apply Env.dpAt
    | apply dpRow
    | apply dpActionAt
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const

private theorem closedDef (p : Env.Finite P b) : Definable₂ (ClosedUnder T b P) := by
  unfold Definable₂ ClosedUnder Read
  repeat' first
    | apply Env.dpAt
    | apply dpActionAt
    | apply dpChainRow
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const
  exact app₄ (R := fun j x y (_ : M) => P.push j x = y) p.act
    (dt_var 4) (dt_var 2) (dt_var 1) (dt_var 0)

theorem familyDef (p : Env.Finite P b) :
    Definable₂ (fun U c => Family P U (Read s b c)) := by
  unfold Definable₂
  simp only [family_iff]
  exact dp_and (boundedDef p) (dp_and (respectsDef T h b) (closedDef p))

#print axioms familyDef
end LTF.TOP3.Command.Relative

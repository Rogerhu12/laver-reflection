import LTF.TOP3.SyntaxMatch
import LTF.TOP3.ColumnInduction

/-! Matching a partial bijection against actual graph assignments.
Only labels strictly below the original tape bound are looked up.
Unmatched coordinates keep their former values. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b x y z i j u e f : M}
  {T : Table s t} {P : Slots T h M} {R : M → M → Prop}

def PartialBijection (R : M → M → Prop) :=
  ∀ {i j x y}, R i j → R x y → (i = x ↔ j = y)

def Coupled (d b : M) (R : M → M → Prop) (e f : M) :=
  ∀ i j, lt i d → lt j d → R i j → ∀ x, At d b e i x ↔ At d b f j x

theorem coupledDef (d b : M) (r : Definable₂ R) : Definable₂ (Coupled d b R) := by
  unfold Definable₂ Coupled
  repeat' first
    | apply dpAt
    | apply app₂ r
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem Coupled.symm (r : Coupled d b R e f) : Coupled d b (fun j i => R i j) f e :=
  fun j i a k q x => (r i j k a q x).symm

theorem coupledMove (p : Finite P b) (d : M) (R : M → M → Prop) :
    Portable (slots p d) (Coupled d b R) := by
  intro k e f sync i j low small hit x
  change At d b (act p d k e) i x ↔ At d b (act p d k f) j x
  rw [(acts p d k e).2,(acts p d k f).2]
  exact and_congr ⟨fun _ => small,fun _ => low⟩ (and_congr Iff.rfl
    (exists_congr fun y => and_congr (sync i j low small hit y) Iff.rfl))

theorem couple (r : Definable₂ R) (inj : PartialBijection R) (g : Good P d b u f) :
    ∃ e, Good P d b u e ∧ Coupled d b R e f := by
  let Q := fun i x =>
    (∃ j, lt j d ∧ R i j ∧ At d b f j x) ∨
    (¬ (∃ j, lt j d ∧ R i j)) ∧ At d b f i x
  have dp : Definable₂ Q := by
    unfold Definable₂ Q
    repeat' first
      | apply dpAt
      | apply app₂ r
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_not
      | apply dp_lt
      | apply dt_var
      | apply dt_const
  obtain ⟨e,norm,_,read⟩ := graph dp d b
  have sync : Coupled d b R e f := by
    intro i j l m h x
    rw [read]
    constructor
    · rintro ⟨_,_,⟨k,_,q,a⟩|⟨bad,_⟩⟩
      · rw [(inj h q).mp rfl]
        exact a
      exact (bad ⟨j,m,h⟩).elim
    exact fun a => ⟨l,a.2.1,.inl ⟨j,m,h,a⟩⟩
  have total (i) (l : lt i d) :
      ∃ j, lt j d ∧ ∀ x, At d b e i x ↔ At d b f j x := by
    by_cases h : ∃ j, lt j d ∧ R i j
    · obtain ⟨j,a,h⟩ := h
      exact ⟨j,a,sync i j l a h⟩
    refine ⟨i,l,?_⟩
    intro x
    rw [read]
    constructor
    · rintro ⟨_,_,⟨j,k,t,_⟩|⟨_,t⟩⟩
      · exact (h ⟨j,k,t⟩).elim
      exact t
    exact fun a => ⟨l,a.2.1,.inr ⟨h,a⟩⟩
  refine ⟨e,⟨norm,?_,?_⟩,sync⟩
  · intro i l
    obtain ⟨j,a,h⟩ := total i l
    obtain ⟨x,v⟩ := g.get a
    exact ⟨x,(h x).mpr v⟩
  intro i x k
  obtain ⟨j,_,a⟩ := total i k.1
  have b := (a x).mp k
  exact ⟨g.ok b,fun z t => g.unique b ((a z).mp t)⟩

theorem updateBoth (p : Finite P b) (inj : PartialBijection R) (r : Coupled d b R e f)
    (l : lt i d) (m : lt j d) (h : R i j) (a : Good P d b u f)
    (c : Good P d b u z) (off : Off d b i e z) :
    ∃ v, Good P d b u v ∧ Off d b j f v ∧ Coupled d b R z v := by
  obtain ⟨y,q⟩ := c.get l
  obtain ⟨v,g,w,k⟩ := install p a m (c.ok q)
  refine ⟨v,g,w,?_⟩
  intro t b ht hb f' x
  by_cases diff : t = i
  · obtain rfl := diff
    obtain rfl := (inj f' h).mp rfl
    exact ⟨fun o => by rw [c.unique o q]; exact k,
      fun o => by rw [g.unique o k]; exact q⟩
  exact (off t diff x).symm.trans ((r _ _ ht hb f' x).trans
    (w _ (fun e => diff ((inj f' h).mpr e)) x))

#print axioms couple
#print axioms updateBoth
end LTF.TOP3.Command.Env

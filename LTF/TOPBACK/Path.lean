import LTF.TOPBACK.Presentation

/-! Histories of internally prescribed length. The stored cells are
arithmetic names. Only one object-level successor is used at a time.
All tests used in the induction range over these names. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]

namespace Presentation
variable (A : Presentation M X) {t m i j u v : M}

/-- The endpoint is a real entry of the same arithmetic list. -/
structure Path (t m : M) : Prop where
  start : ∃ a, Gets t (num 0) a ∧ ∀ x, ¬ A.mem x (A.read a)
  next : ∀ i, lt i m → ∃ a b, Gets t i a ∧ Gets t (S i) b ∧
    B.IsSucc A.mem (A.read a) (A.read b)

private def Walk (m : M) := ∀ a, ∃ t, Gets t (num 0) a ∧
  ∀ i, lt i m → ∃ x y, Gets t i x ∧ Gets t (S i) y ∧ B.IsSucc A.mem (A.read x) (A.read y)

private theorem walkDef : Definable A.Walk := by
  unfold Definable Walk S
  repeat' first
    | apply app₂ A.succDef
    | apply dpGets
    | apply dp_all
    | apply dp_ex
    | apply dp_and
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

variable [IsPA M]

private theorem walk (put : Critical.Adjoin A.mem) (m : M) : A.Walk m := by
  apply induction_on m A.walkDef
  · exact fun a => ⟨pair a (num 0),gets_first _ _,fun i hi => (not_lt_zero i hi).elim⟩
  intro n ih a
  obtain ⟨b,ab⟩ := put (A.read a) (A.read a)
  obtain ⟨u,rfl⟩ := A.onto b
  obtain ⟨t,first,steps⟩ := ih u
  refine ⟨pair a t,gets_first _ _,?_⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · exact ⟨_,_,gets_first _ _,gets_next a first,ab⟩
  have before : lt j n := by
    rcases lt_succ.mp hi with l | l
    · exact lt_trans (lt_succ_self _) l
    rw [← l]
    exact lt_succ_self _
  obtain ⟨x,y,hx,hy,p⟩ := steps j before
  exact ⟨_,_,gets_next a hx,gets_next a hy,p⟩

theorem path (put : Critical.Adjoin A.mem) (empty : ∃ z, ∀ x, ¬ A.mem x z) (m : M) :
    ∃ t, A.Path t m := by
  obtain ⟨z,e⟩ := empty
  obtain ⟨a,rfl⟩ := A.onto z
  obtain ⟨t,h,n⟩ := A.walk put m a
  exact ⟨t,⟨a,h,e⟩,n⟩

namespace Path
variable {A : Presentation M X} (p : A.Path t m)
include p

theorem total (small : le i m) : ∃ a, Gets t i a := by
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · obtain ⟨a,h,_⟩ := p.start
    exact ⟨a,h⟩
  obtain ⟨_,b,_,h,_⟩ := p.next j (lt_of_lt_of_le (lt_succ_self _) small)
  exact ⟨b,h⟩

theorem readZero (z : Gets t (num 0) u) : ∀ x, ¬ A.mem x (A.read u) := by
  obtain ⟨a,g,h⟩ := p.start
  rw [gets_unique z g]
  exact h

theorem readSucc (small : le (S i) m) (a : Gets t i u) (b : Gets t (S i) v) :
    B.IsSucc A.mem (A.read u) (A.read v) := by
  obtain ⟨x,y,hx,hy,step⟩ := p.next i (lt_of_lt_of_le (lt_succ_self _) small)
  rw [gets_unique a hx,gets_unique b hy]
  exact step

theorem induct {P : M → M → Prop} (dp : Definable₂ P)
    (base : ∀ a, Gets t (num 0) a → P (num 0) a)
    (succ : ∀ i, lt i m → ∀ a b, Gets t i a → Gets t (S i) b →
      B.IsSucc A.mem (A.read a) (A.read b) → P i a → P (S i) b)
    (small : le i m) (cell : Gets t i u) : P i u := by
  let Q := fun n => le n m → ∀ x, Gets t n x → P n x
  have dq : Definable Q := by
    have dg := gets_def t
    unfold Q le
    definable
  have h : Q i := by
    apply induction_on i dq
    · exact fun _ => base
    intro j ih low y hy
    have l := lt_of_lt_of_le (lt_succ_self j) low
    obtain ⟨x,hx⟩ := p.total (le_of_lt l)
    exact succ j l x y hx hy (p.readSucc low hx hy) (ih (le_of_lt l) x hx)
  exact h small u cell

theorem natural (small : le i m) (cell : Gets t i u) : InOmega A.mem (A.read u) := by
  apply (Critical.natural _).mpr
  intro Y zero succ
  obtain ⟨y,rfl⟩ := A.onto Y
  have dp : Definable₂ (fun (_ x : M) => A.mem (A.read x) (A.read y)) :=
    app₂ A.edgeDef (dt_var 1) (dt_const _)
  exact p.induct dp (fun _ h => zero _ (p.readZero h))
    (fun _ _ _ _ _ _ e ih => succ _ ih _ e) small cell

end Path
end Presentation
#print axioms Presentation.path
#print axioms Presentation.Path.induct
#print axioms Presentation.Path.natural
end LTF.TOPBACK

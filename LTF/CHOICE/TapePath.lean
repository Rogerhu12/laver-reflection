import LTF.CHOICE.TapeWitness
import LTF.H6.Join
import LTF.H6.Domain

/-! Finite prefixes of the deterministic Henkin construction. The step
picks the least new state, so independent coded prefixes are compatible. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.EXPORT.SchemeLogic
open LTF.H6
variable {s n m : M}

def Next (n p q : M) := Consistent q ∧ Implies q p ∧ Decides n q
def Tick (n p q : M) := Next n p q ∧ ∀ t, lt t q → ¬ Next n p t

theorem nextDef : Definable₄ (fun (_ : M) => Next (M := M)) := by
  unfold Definable₄ Next
  exact dp_and (app₁ consistentDef (dt_var 3))
    (dp_and (app₂ impliesDefinable (dt_var 3) (dt_var 2))
      (app₂ decidesDef (dt_var 1) (dt_var 3)))

theorem tickDef : Definable₄ (fun (_ : M) => Tick (M := M)) := by
  unfold Definable₄ Tick
  apply dp_and nextDef
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 4))
    (dp_not (app₄ nextDef (dt_const (num 0)) (dt_var 2) (dt_var 3) (dt_var 0)))

theorem tick (n : M) (h : Consistent p) : ∃ q, Tick n p q := by
  have d : Definable (Next n p) := by
    unfold Definable
    exact app₄ nextDef (dt_const (num 0)) (dt_const n) (dt_const p) (dt_var 0)
  obtain ⟨q,g⟩ := extend h n
  exact Names.least d q g

theorem Tick.unique (l : Tick n p q) (r : Tick n p a) : q = a :=
  le_antisymm (le_of_not_lt (fun bad => l.2 a bad r.1))
    (le_of_not_lt (fun bad => r.2 q bad l.1))

def Closed (s t : M) :=
  ∀ i p, mark t i p →
    (i = num 0 ∧ p = s) ∨ ∃ j a, i = S j ∧ mark t j a ∧ Tick j a p

def At (s n q : M) := ∃ t, mark t n q ∧ Closed s t

theorem atDef (s : M) : Definable₂ (At s) := by
  unfold Definable₂ At Closed
  apply dp_ex
  apply dp_and (dp_mark (dt_var 0) (dt_var 1) (dt_var 2))
  apply dp_all
  apply dp_all
  apply dp_imp (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_or
  · exact dp_and (dp_eq (dt_var 1) (dt_const (num 0))) (dp_eq (dt_var 0) (dt_const s))
  apply dp_ex
  apply dp_ex
  apply dp_and
  · unfold S
    definable
  exact dp_and (dp_mark (dt_var 4) (dt_var 1) (dt_var 0))
    (app₄ tickDef (dt_const (num 0)) (dt_var 1) (dt_var 0) (dt_var 2))

theorem initial (s : M) : At s (num 0) s := by
  obtain ⟨t,g⟩ := Diagonal.singleton (num 0) s
  exact ⟨t,(g _ _).mpr ⟨rfl,rfl⟩,fun i p h => .inl ((g i p).mp h)⟩

theorem At.start (h : At s (num 0) p) : p = s := by
  obtain ⟨t,m,g⟩ := h
  rcases g _ _ m with ⟨_,eq⟩ | ⟨j,a,e,_⟩
  · exact eq
  exact (succ_ne_zero j e.symm).elim

theorem At.previous (h : At s (S n) q) : ∃ p, At s n p ∧ Tick n p q := by
  obtain ⟨t,m,g⟩ := h
  rcases g _ _ m with ⟨e,_⟩ | ⟨j,a,e,h,k⟩
  · exact (succ_ne_zero n e).elim
  have eq := succ_inj e
  subst j
  exact ⟨a,⟨t,h,g⟩,k⟩

theorem At.next (h : At s n p) (k : Tick n p q) : At s (S n) q := by
  obtain ⟨t,m,g⟩ := h
  obtain ⟨v,b⟩ := Diagonal.singleton (S n) q
  obtain ⟨r,w⟩ := Join.combine t v
  have keep : ∀ i a, mark t i a → mark r i a := fun i a u => (w i a).mpr (.inl u)
  refine ⟨r,(w _ _).mpr (.inr ((b _ _).mpr ⟨rfl,rfl⟩)),?_⟩
  intro i a hit
  rcases (w i a).mp hit with old | last
  · rcases g i a old with base | ⟨j,u,eq,h,k⟩
    · exact .inl base
    exact .inr ⟨j,u,eq,keep _ _ h,k⟩
  obtain ⟨rfl,rfl⟩ := (b i a).mp last
  exact .inr ⟨n,p,rfl,keep n p m,k⟩

theorem stage (hs : Consistent s) (n : M) : ∃ q, At s n q ∧ Consistent q := by
  let P := fun i => ∃ q, At s i q ∧ Consistent q
  have d : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and (app₂ (atDef s) (dt_var 1) (dt_var 0)) (app₁ consistentDef (dt_var 0))
  apply induction_on n d
  · exact ⟨s,initial s,hs⟩
  rintro i ⟨p,hp,w⟩
  obtain ⟨q,k⟩ := tick i w
  exact ⟨q,hp.next k,k.1.1⟩

theorem At.unique (l : At s n p) (r : At s n q) : p = q := by
  let P := fun i => ∀ p q, At s i p → At s i q → p = q
  have d : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    exact dp_imp (app₂ (atDef s) (dt_var 2) (dt_var 1))
      (dp_imp (app₂ (atDef s) (dt_var 2) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))
  suffices P n from this p q l r
  apply induction_on n d
  · exact fun _ _ a b => a.start.trans b.start.symm
  intro i ih u v a b
  obtain ⟨p,h,k⟩ := a.previous
  obtain ⟨q,g,t⟩ := b.previous
  have eq := ih p q h g
  subst q
  exact k.unique t

theorem At.good (h : At s n p) (hs : Consistent s) : Consistent p := by
  obtain ⟨q,hq,w⟩ := stage hs n
  exact (h.unique hq).symm ▸ w

theorem At.mono (hs : Consistent s) (l : At s m p) (r : At s n q) (mn : le m n) :
    Implies q p := by
  let P := fun i => ∀ a, At s i a → le m i → Implies a p
  have d : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp (app₂ (atDef s) (dt_var 1) (dt_var 0))
    apply dp_imp
    · unfold le
      definable
    exact app₂ impliesDefinable (dt_var 0) (dt_const p)
  have same : ∀ i a, At s i a → m = i → Implies a p := by
    intro i a t e
    subst i
    rw [t.unique l]
    exact Implies.refl (formed (l.good hs).1)
  suffices P n from this q r mn
  apply induction_on n d
  · exact fun a t h => same _ _ t (h.resolve_left (not_lt_zero m))
  intro i ih a t h
  rcases h with h | eq
  · obtain ⟨b,u,k⟩ := t.previous
    exact k.1.2.1.trans (ih b u (lt_succ.mp h))
  exact same _ _ t eq

#print axioms stage
#print axioms At.mono
end LTF.CHOICE.Henkin

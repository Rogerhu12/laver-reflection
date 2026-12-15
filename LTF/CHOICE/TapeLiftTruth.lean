import LTF.CHOICE.Scope
import LTF.CHOICE.TapeLiftForce

namespace LTF.CHOICE.Poset
open G B.Fm
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {C : P.Context H} {R S : X → Prop} {A B : Prop}

structure Denotes (C : P.Context H) (R : X → Prop) (A : Prop) : Prop where
  mono : P.order.Open (fun p => R p.val)
  truth : A ↔ ∃ p : P.Cond, H p ∧ R p.val

theorem Denotes.congr (v : Denotes C R A) (h : A ↔ B) : Denotes C R B :=
  ⟨v.mono,h.symm.trans v.truth⟩

theorem Denotes.both (v : Denotes C R A) (w : Denotes C S B) :
    Denotes C (fun t => R t ∧ S t) (A ∧ B) := by
  refine ⟨fun h a => ⟨v.mono h a.1,w.mono h a.2⟩,?_⟩
  rw [v.truth,w.truth]
  constructor
  · rintro ⟨⟨p,h,a⟩,⟨q,k,b⟩⟩
    obtain ⟨z,m,l,j⟩ := C.gen.meet h k
    exact ⟨z,m,v.mono l a,w.mono j b⟩
  exact fun ⟨p,h,a,b⟩ => ⟨⟨p,h,a⟩,p,h,b⟩

theorem Denotes.neg (v : Denotes C R A) (d : Unary r R) :
    Denotes C (P.Avoids R) (¬ A) := by
  constructor
  · intro p q l a t u
    exact a t (u.trans (belowOfLe l) p.property)
  rw [v.truth]
  constructor
  · intro no
    obtain ⟨p,h,a|a⟩ := chooseSide C R d
    · exact (no ⟨p,h,a⟩).elim
    exact ⟨p,h,a⟩
  rintro ⟨p,h,a⟩ ⟨q,k,b⟩
  obtain ⟨z,_,l,j⟩ := C.gen.meet h k
  exact a _ (belowOfLe l) (v.mono j b)

theorem Denotes.existsName {U : X → X → Prop} {F : X → Prop}
    (h : ∀ x, Denotes C (U x) (F x)) :
    Denotes C (fun t => ∃ x, U x t) (∃ x, F x) := by
  constructor
  · rintro p q l ⟨x,m⟩
    exact ⟨x,(h x).mono l m⟩
  constructor
  · rintro ⟨x,d⟩
    obtain ⟨p,k,u⟩ := (h x).truth.mp d
    exact ⟨p,k,x,u⟩
  rintro ⟨p,k,x,u⟩
  exact ⟨x,(h x).truth.mpr ⟨p,k,u⟩⟩

theorem counterPure (P : Poset r) (e : Nat → X) (j : Nat) (p : LTF.B.Fm) :
    Unary r (fun t => ∃ x, P.Avoids (P.Forces p (setAt e j x)) t) := by
  intro Γ instScope a h
  apply TypedPure.ex
  unfold Avoids
  apply TypedPure.all
  apply TypedPure.imp (P.pureBelow .top (.wk (.wk h)))
  apply TypedPure.neg
  refine Transport.forceDef P p (fun z : X × X × Γ => setAt e j z.2.1) ?_ .top
  intro k
  by_cases u : k = j
  · simp only [setAt,if_pos u]
    exact .wk .top
  simp only [setAt,if_neg u]
  exact .param _

theorem forceTruth (C : P.Context H) (p : LTF.B.Fm) (e : Nat → X) :
    Denotes C (P.Forces p e) (Holds C.mem (fun j => C.eval (e j)) p) := by
  induction p generalizing e with
  | eq j k =>
    refine ⟨?_,C.eq_eval⟩
    intro p q l h
    exact Equates.weaken C.rows C.sep p.property h (belowOfLe l)
  | mem j k =>
    refine ⟨?_,C.activeAt _ _⟩
    rintro p q l ⟨x,m,a⟩
    exact ⟨x,m.mono p.property (belowOfLe l),a.weaken C.rows C.sep p.property (belowOfLe l)⟩
  | neg p ih => exact (ih e).neg (Transport.forcePure P p e)
  | imp p q ih jh =>
    have v := (ih e).both ((jh e).neg (Transport.forcePure P q e))
    have d : Unary r (fun t => P.Forces p e t ∧ P.Avoids (P.Forces q e) t) :=
      fun a => .both (Transport.forcePure P p e a) (Transport.forcePure P (.neg q) e a)
    apply (v.neg d).congr
    exact ⟨fun f x => Classical.byContradiction (fun n => f ⟨x,n⟩),fun g h => h.2 (g h.1)⟩
  | all j p ih =>
    have t := Denotes.existsName
      (U := fun x => P.Avoids (P.Forces p (setAt e j x)))
      (F := fun x => ¬ Holds C.mem (fun k => C.eval (setAt e j x k)) p)
      (fun x => (ih _).neg (Transport.forcePure P p (setAt e j x)))
    apply (t.neg (counterPure P e j p)).congr
    have eq (x : X) : (fun k => C.eval (setAt e j x k)) =
        setAt (fun k => C.eval (e k)) j (C.eval x) := by
      funext k
      unfold setAt
      split <;> rfl
    simp only [eq,Holds]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := C.rep y
      exact Classical.byContradiction (fun n => h ⟨x,n⟩)
    exact fun h ⟨x,n⟩ => n (h _)

#print axioms forceTruth
end LTF.CHOICE.Poset

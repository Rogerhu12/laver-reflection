import LTF.TOP3.PayGraph

/-! T3-R. Two temporary variables and the exact localizations in the
binary compiler. Only the operation on the two computed arguments
requires a recursive finite graph strategy. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff

def Kernel (g : B.ArithGraph.Ternary) (f : M → M → M) := ∀ a b : M,
  Large (fun c => ∀ (θ : Env M), θ 0 = beta a → θ 1 = beta b →
    Decides c θ (g (j := 3) 0 1 2).body (θ 2 = beta (f a b)))

structure Kernels (M : Type) [Ops M] [IsPA M] : Prop where
  plus : Kernel B.ArithGraph.addition (add (M := M))
  times : Kernel B.ArithGraph.multiplication (mul (M := M))
  power : Kernel B.ArithGraph.exponentiation (pow (M := M))

private theorem localThree (g : B.ArithGraph.Ternary)
    (r : Room e (loc 0 (high i) (loc 1 (high j)
      (loc 2 (high k) (num (g (j := 3) 0 1 2).body.code)))) b)
    (l : Lookup e (high i) (History.beta v)) (s : Lookup e (high j) (History.beta w))
    (o : Lookup e (high k) z)
    (f : ∀ θ : Env M, θ 0 = beta v → θ 1 = beta w →
      Decides b θ (g (j := 3) 0 1 2).body (θ 2 = beta x)) :
    Response e (loc 0 (high i) (loc 1 (high j)
      (loc 2 (high k) (num (g (j := 3) 0 1 2).body.code)))) (z = History.beta x) := by
  apply r.localize 0 (high_ne_low i 0 (by decide)) l
  intro t m rt
  have st := m.1.2 _ (high_ne_low j 0 (by decide)) _ s
  have ot := m.1.2 _ (high_ne_low k 0 (by decide)) _ o
  apply rt.localize 1 (high_ne_low j 1 (by decide)) st
  intro u n ru
  have lu := n.1.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) _ m.1.1
  have ou := n.1.2 _ (high_ne_low k 1 (by decide)) _ ot
  apply ru.localize 2 (high_ne_low k 2 (by decide)) ou
  intro a h ra
  have la := h.1.2 (num 0) (fun eq => (by decide : (0 : Nat) ≠ 2) (num_inj.mp eq)) _ lu
  have sa := h.1.2 (num 1) (fun eq => (by decide : (1 : Nat) ≠ 2) (num_inj.mp eq)) _ n.1.1
  obtain ⟨θ,ok⟩ := Binders.assignmentAt ra.1
  have ans := f θ ((beta_iff ..).mpr (Diagonal.unique (ok 0) la))
    ((beta_iff ..).mpr (Diagonal.unique (ok 1) sa))
  rw [Diagonal.unique h.1.1 (ok 2)]
  exact (ans.toResponse ok ra).change (beta_iff ..)

theorem operationGraph {g : B.ArithGraph.Ternary} {f : M → M → M}
    (kernel : Kernel g f) (bound : le d j) (hz : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt g j z p q) z (f v w) := by
  obtain ⟨i,rfl,lo,hi⟩ := hz
  have pay := (Large.bound (History.beta v)).both (Large.bound (History.beta w))
  apply ((Large.both left right).both (pay.both (kernel v w))).map
  rintro b ⟨⟨l,s⟩,⟨pv,pw⟩,h⟩ e input r x hx
  apply r.two bound input l s (le_of_lt pv) (le_of_lt pw)
  intro t u m n ru
  have lt' := n.1.2 _ (adjacent j) _ m.1.1
  have xt := m.1.2 _ (fresh_ne ⟨i,rfl,lo,hi⟩) _ hx
  have xu := n.1.2 _ (fresh_ne (fresh_more ⟨i,rfl,lo,hi⟩)) _ xt
  exact localThree g ru lt' n.1.1 xu h

theorem relationClaim (tag : Nat) (left : Graph d a p (high d) v)
    (right : Graph d a q (high (S d)) w)
    (f : ∀ e, Lookup e (high d) (History.beta v) → Lookup e (high (S d)) (History.beta w) →
      Response e (bin tag (high d) (high (S d))) P) :
    Claim d a (relationAt tag d p q) P := by
  have pay := (Large.bound (History.beta v)).both (Large.bound (History.beta w))
  apply ((Large.both left right).both pay).map
  rintro b ⟨⟨l,s⟩,pv,pw⟩ e input r
  apply r.two (le_refl _) input l s (le_of_lt pv) (le_of_lt pw)
  intro t u m n _
  exact f u (n.1.2 _ (adjacent d) _ m.1.1) n.1.1

theorem equalityClaim (left : Graph d a p (high d) v)
    (right : Graph d a q (high (S d)) w) :
    Claim d a (relationAt 0 d p q) (v = w) := by
  apply relationClaim 0 left right
  intro e l s
  exact (Response.eq l s).change ⟨fun eq => (Names.ord_inj eq).2,congrArg History.beta⟩

theorem membershipClaim (left : Graph d a p (high d) v)
    (right : Graph d a q (high (S d)) w) :
    Claim d a (relationAt 1 d p q) (lt v w) := by
  apply relationClaim 1 left right
  intro e l s
  exact (Response.mem l s).change
    ⟨fun h => ((Names.comparable.mp h).resolve_left (lt_irrefl _)).2,
      fun h => Names.comparable.mpr (.inr ⟨rfl,h⟩)⟩

#print axioms operationGraph
#print axioms equalityClaim
#print axioms membershipClaim
end LTF.TOP3.Signs

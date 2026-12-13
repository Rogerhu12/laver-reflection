import LTF.B.FromTape.WalkScope

/-! A relational interpretation of the actual set-language builders.
The same induction proves formation, movement of the three parameters,
and invariance under opening any other name. The latter must allow
collisions with local binders. -/
namespace LTF.B.FromTape.Witness.Walk.Templates
open LTF.A.Model
open Translate.Graph
open Source (negS impS andS orS iffS)
open LTF.B.FromTape.Syntax (Formed)
open Change (Result)
variable {M : Type} [Ops M]

structure Kit (M : Type) [Ops M] where
  name : M → M → Prop
  out : Z M → Z M → Prop
  eqn : ∀ {x y u v}, name x u → name y v → out (eqZ x y) (eqZ u v)
  mem : ∀ {x y u v}, name x u → name y v → out (memZ x y) (memZ u v)
  neg : ∀ {p q}, out p q → out (notZ p) (notZ q)
  imp : ∀ {p q a b}, out p q → out a b → out (joinZ impS p a) (joinZ impS q b)
  all : ∀ {p q : M → Z M}, (∀ a b, name a b → out (p a) (q b)) → out (allZ p) (allZ q)

def Built (src : M → M → M → Z M) : Prop :=
  ∀ (k : Kit M) {x u y v z w}, k.name x u → k.name y v → k.name z w →
    k.out (src x y z) (src u v w)

namespace Kit
variable (k : Kit M) {x u y v z w : M} {p q a b : Z M}

theorem conj (h : k.out p q) (s : k.out a b) :
    k.out (joinZ andS p a) (joinZ andS q b) :=
  k.neg (k.imp h (k.neg s))

theorem disj (h : k.out p q) (s : k.out a b) :
    k.out (joinZ orS p a) (joinZ orS q b) := k.imp (k.neg h) s

theorem equiv (h : k.out p q) (s : k.out a b) :
    k.out (joinZ iffS p a) (joinZ iffS q b) := k.conj (k.imp h s) (k.imp s h)

theorem ex {f g : M → Z M} (h : ∀ a b, k.name a b → k.out (f a) (g b)) :
    k.out (exZ f) (exZ g) :=
  k.neg (k.all (p := fun a => notZ (f a)) (q := fun b => notZ (g b))
    (fun a b e => k.neg (h a b e)))

theorem onDomain {f g : M → Z M} (e : k.name x u)
    (h : ∀ a b, k.name a b → k.out (f a) (g b)) :
    k.out (onSet x f) (onSet u g) := by
  unfold onSet
  apply k.all
  intro a b r
  exact k.imp (k.mem r e) (h a b r)

theorem within {f g : M → Z M} (e : k.name x u)
    (h : ∀ a b, k.name a b → k.out (f a) (g b)) :
    k.out (inSet x f) (inSet u g) := by
  unfold inSet
  apply k.ex
  intro a b r
  exact k.conj (k.mem r e) (h a b r)

theorem empty (e : k.name x u) : k.out (emptyZ x) (emptyZ u) := by
  unfold emptyZ
  apply k.all
  intro _ _ r
  exact k.neg (k.mem r e)

theorem successor (e : k.name x u) (f : k.name y v) :
    k.out (succZ x y) (succZ u v) := by
  unfold succZ
  apply k.all
  intro _ _ r
  exact k.equiv (k.mem r f) (k.disj (k.mem r e) (k.eqn r e))

theorem doubleton (e : k.name x u) (f : k.name y v) (g : k.name z w) :
    k.out (pairZ x y z) (pairZ u v w) := by
  unfold pairZ
  apply k.all
  intro _ _ r
  exact k.equiv (k.mem r e) (k.disj (k.eqn r f) (k.eqn r g))

theorem orderedPair (e : k.name x u) (f : k.name y v) (g : k.name z w) :
    k.out (ordered x y z) (ordered u v w) := by
  unfold ordered ex₂
  apply k.ex
  intro _ _ m
  apply k.ex
  intro _ _ n
  exact k.conj (k.doubleton m f f) (k.conj (k.doubleton n f g) (k.doubleton e m n))

theorem entry (e : k.name x u) (f : k.name y v) (g : k.name z w) :
    k.out (atZ x y z) (atZ u v w) := by
  unfold atZ
  apply k.within e
  intro _ _ r
  exact k.orderedPair r f g

theorem function (e : k.name x u) (f : k.name y v) :
    k.out (functionOn x y) (functionOn u v) := by
  unfold functionOn
  apply k.conj
  · apply k.onDomain e
    intro _ _ r
    apply k.within f
    intro _ _ s
    apply k.ex
    intro _ _ t
    exact k.orderedPair r s t
  · apply k.onDomain f
    intro _ _ r
    apply k.ex
    intro _ _ s
    apply k.conj (k.entry e r s)
    apply k.all
    intro _ _ t
    exact k.imp (k.entry e r t) (k.eqn s t)

theorem iter {base init : M → Z M} {next step : M → M → Z M}
    (hb : ∀ a b, k.name a b → k.out (base a) (init b))
    (hn : ∀ a b c d, k.name a b → k.name c d → k.out (next a c) (step b d))
    (e : k.name y v) (f : k.name z w) :
    k.out (iterateZ base next y z) (iterateZ init step v w) := by
  unfold iterateZ ex₃ ex₂
  apply k.ex
  intro _ _ D
  apply k.ex
  intro _ _ F
  apply k.ex
  intro _ _ O
  apply k.conj (k.successor e D)
  apply k.conj (k.function F D)
  apply k.conj (k.empty O)
  apply k.conj
  · apply k.ex
    intro _ _ i
    exact k.conj (hb _ _ i) (k.entry F O i)
  apply k.conj (k.entry F e f)
  apply k.onDomain e
  intro _ _ i
  apply k.ex
  intro _ _ j
  apply k.ex
  intro _ _ s
  apply k.ex
  intro _ _ t
  exact k.conj (k.successor i j)
    (k.conj (k.entry F i s) (k.conj (k.entry F j t) (hn _ _ _ _ s t)))

end Kit

theorem add : Built (addZ (M := M)) := by
  intro k x u y v z w h e f
  unfold addZ
  refine k.iter ?_ ?_ e f
  · intro _ _ a
    exact k.eqn h a
  · intro _ _ _ _ a b
    exact k.successor a b

theorem mul : Built (mulZ (M := M)) := by
  intro k x u y v z w h e f
  unfold mulZ
  refine k.iter ?_ ?_ e f
  · intro _ _ a
    exact k.empty a
  · intro _ _ _ _ a b
    exact add k a h b

theorem pow : Built (powZ (M := M)) := by
  intro k x u y v z w h e f
  unfold powZ
  refine k.iter ?_ (fun _ _ _ _ a b => mul k a h b) e f
  intro _ _ a
  apply k.ex
  intro _ _ r
  exact k.conj (k.empty r) (k.successor r a)

variable [IsPA M] {src : M → M → M → Z M} {x u y v z w a i t : M}

private def syntaxKit (M : Type) [Ops M] [IsPA M] : Kit M where
  name := fun _ _ => True
  out := fun p _ => ∀ a, Formed (p a)
  eqn := fun _ _ _ => Syntax.eqF _ _
  mem := fun _ _ _ => Syntax.memF _ _
  neg := fun h a => Syntax.neg (h a)
  imp := fun h g a => Syntax.imp (h a) (g a)
  all := fun h a => Syntax.all a (h a a trivial (S a))

private def shiftKit (i t : M) : Kit M where
  name := Source.Change i t
  out := fun p q => ∀ a, lt i a → Result i t (p a) (q a)
  eqn := fun e f _ _ => Result.eqF e f
  mem := fun e f _ _ => Result.mem e f
  neg := fun h a l => (h a l).neg
  imp := fun h g a l => (h a l).imp (g a l)
  all := by
    intro p q h a l
    have ne := (Change.diff l).symm
    exact Result.all ne (h a a (.inr ⟨ne,rfl⟩) (S a) (lt_trans l (lt_succ_self a)))

private def silentKit (i : M) : Kit M where
  name := fun x _ => x ≠ i
  out := fun p _ => ∀ a, Stable i (p a)
  eqn := fun e f _ => Stable.eqF e f
  mem := fun e f _ => Stable.mem e f
  neg := fun h a => (h a).neg
  imp := fun h g a => (h a).imp (g a)
  all := fun h a => Stable.all (fun e => h a a e (S a))

theorem Built.formed (h : Built src) (x y z a : M) : Formed (src x y z a) :=
  h (syntaxKit M) (x := x) (u := x) (y := y) (v := y) (z := z) (w := z)
    trivial trivial trivial a

theorem Built.move (h : Built src) (l : lt i a) (e : Source.Change i t x u)
    (f : Source.Change i t y v) (g : Source.Change i t z w) :
    Result i t (src x y z a) (src u v w a) := h (shiftKit i t) e f g a l

theorem Built.quiet (h : Built src) (e : x ≠ i) (f : y ≠ i) (g : z ≠ i) :
    Stable i (src x y z a) :=
  h (silentKit i) (x := x) (u := x) (y := y) (v := y) (z := z) (w := z) e f g a

#check Built.move
#print axioms Built.move
#print axioms Built.quiet
#print axioms add
#print axioms mul
#print axioms pow
end LTF.B.FromTape.Witness.Walk.Templates

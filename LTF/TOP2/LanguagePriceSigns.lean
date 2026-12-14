import LTF.TOP2.LanguagePrice

/-!
# Two common steps after the paid branch decisions

A negative request may already be the negative sign, or may carry a
specified counterexample. In the latter case the positive universal
clashes with that counterexample. Command.Reject.now then produces
the ordinary negative sign at the next point. This step is shared by
all the requests. A second common step gives the reverse direction
of Boolean implication. The code and both signs below refer to the
same final point and the same arithmetic table.

Here d counts the decisions. The actual trial has to supply at least
cost d n steps, where n is a separately retained suffix.
-/
namespace LTF.TOP2.Price
open LTF.A.Model
variable {M W : Type} [Ops M] {step : M → W → W → Prop}
    {P : W → Prop} {yes no request : M → W → Prop} {d n u i a b c : M}
    {x y : W}

def cost (d n : M) := add d (add (num 1) (add (num 1) n))

def Persists (step : M → W → W → Prop) (A : W → Prop) :=
  ∀ {x y}, step (num 1) x y → A x → A y

def Exclusive (yes no : M → W → Prop) (d : M) :=
  ∀ i, lt i d → ∀ w, yes i w → no i w → False

structure Signed (yes no request : M → W → Prop) (x y : W) (d u : M) : Prop where
  middle : ∀ i, lt i d → (bit u i ↔ yes i x) ∧ (¬ bit u i ↔ no i x)
  last : ∀ i, lt i d → (bit u i ↔ yes i y) ∧ (¬ bit u i ↔ no i y)
  installed : ∀ i, lt i d → (¬ bit u i ↔ request i y)

variable [IsPA M]

/-- The recovered signs are read at x. They persist to y where all
decisions are coded at one address. For an ordinary negative request,
recover is just stability. For a designated negative instance, apply
U.reject.now with the test asserting that instance. -/
theorem Book.payWith (raw : Book step P yes no d)
    (ticket : Branches step P yes request d)
    (dp : Definable₂ (Paid step P yes request d))
    (split : ∀ {m w v}, step (add (num 1) m) w v →
      ∃ t, step (num 1) w t ∧ step m t v)
    (keep : Persists step P)
    (positive : ∀ i, lt i d → Persists step (yes i))
    (negative : ∀ i, lt i d → Persists step (no i))
    (retain : ∀ i, lt i d → Persists step (request i))
    (clash : Exclusive yes no d) (exclude : Exclusive yes request d)
    (recover : ∀ i, lt i d → ∀ {w v}, step (num 1) w v → request i w → no i v)
    (start : ∃ w v, step (cost d n) w v ∧ P w) :
    ∃ w x y v z u, step (num 1) w x ∧ step (num 1) x y ∧ step n y v ∧
      P y ∧ raw.window n z ∧ raw.code y z ∧ lt u (pow (num 2) d) ∧
      Signed yes no request x y d u ∧
      ∀ i, lt i d → (bit u i ↔ raw.pos i z) ∧ (¬ bit u i ↔ raw.neg i z) := by
  obtain ⟨w,v,run,p,all⟩ := paidAt (n := add (num 1) (add (num 1) n)) ticket dp start
  obtain ⟨x,wx,xv⟩ := split run
  obtain ⟨y,xy,yv⟩ := split xv
  have py := keep xy (keep wx p)
  obtain ⟨z,win,code⟩ := raw.locate yv py
  have desc : Definable (fun i => raw.pos i z) :=
    app₂ raw.posDef (dt_var 0) (dt_const z)
  obtain ⟨u,bound,bits⟩ := comprehension desc d
  have atY (i : M) (hi : lt i d) : bit u i ↔ yes i y :=
    (bits i hi).trans (raw.posAt code i hi)
  have byX (i : M) (hi : lt i d) : yes i x ∨ no i x :=
    (all i hi).imp (positive i hi wx) (recover i hi wx)
  have first (i : M) (hi : lt i d) : bit u i ↔ yes i x := by
    refine ⟨fun hit => ?_,fun yesX => (atY i hi).mpr (positive i hi xy yesX)⟩
    exact (byX i hi).resolve_right (fun bad =>
      clash i hi y ((atY i hi).mp hit) (negative i hi xy bad))
  have negX (i : M) (hi : lt i d) : ¬ bit u i ↔ no i x :=
    ⟨fun miss => (byX i hi).resolve_left (fun h => miss ((first i hi).mpr h)),
     fun bad hit => clash i hi x ((first i hi).mp hit) bad⟩
  have negY (i : M) (hi : lt i d) : ¬ bit u i ↔ no i y :=
    ⟨fun miss => negative i hi xy ((negX i hi).mp miss),
     fun bad hit => clash i hi y ((atY i hi).mp hit) bad⟩
  refine ⟨w,x,y,v,z,u,wx,xy,yv,py,win,code,bound,?_,?_⟩
  · refine ⟨fun i hi => ⟨first i hi,negX i hi⟩,fun i hi => ⟨atY i hi,negY i hi⟩,?_⟩
    intro i hi
    refine ⟨fun miss => ?_,fun bad hit => exclude i hi y ((atY i hi).mp hit) bad⟩
    apply retain i hi xy
    apply retain i hi wx
    exact (all i hi).resolve_left (fun h => miss ((first i hi).mpr (positive i hi wx h)))
  · intro i hi
    exact ⟨bits i hi,(negY i hi).trans (raw.negAt code i hi).symm⟩

namespace Signed

variable (s : Signed yes no request x y d u)
include s

theorem flip (hc : lt c d) (ha : lt a d) (rule : yes c y ↔ no a y) :
    bit u c ↔ ¬ bit u a :=
  (s.last c hc).1.trans (rule.trans (s.last a ha).2.symm)

/-- Apply the two instances of Command.Reject.now to the same last
step. The tests used as side conditions are the negative antecedent
and the positive consequent. -/
theorem arrow (ha : lt a d) (hb : lt b d) (hc : lt c d)
    (run : step (num 1) x y) (clash : Exclusive yes no d)
    (block : ∀ {w}, yes a w ∧ no b w → yes c w → False)
    (left : (∀ {w}, no a w → yes a w ∧ no b w → False) →
      step (num 1) x y → no a x → yes c y)
    (right : (∀ {w}, yes b w → yes a w ∧ no b w → False) →
      step (num 1) x y → yes b x → yes c y) :
    bit u c ↔ (bit u a → bit u b) := by
  constructor
  · intro hc' ha'
    apply Classical.byContradiction
    intro miss
    exact block ⟨(s.last a ha).1.mp ha',(s.last b hb).2.mp miss⟩ ((s.last c hc).1.mp hc')
  · intro h
    apply (s.last c hc).1.mpr
    by_cases hit : bit u a
    · exact right (fun {w} pos bad => clash b hb w pos bad.2)
        run ((s.middle b hb).1.mp (h hit))
    · exact left (fun {w} neg bad => clash a ha w bad.1 neg)
        run ((s.middle a ha).2.mp hit)

/-- Only addresses below d are queried. A positive universal precludes
each counterexample. For a negative universal it suffices to look up
the designated name j, when that instance is within the same bound. -/
theorem universal (hc : lt c d) (sub : M → M) (j : M)
    (block : ∀ i, lt (sub i) d → no (sub i) y → yes c y → False)
    (specified : lt (sub j) d → request c y → no (sub j) y) :
    (∀ i, lt (sub i) d → bit u c → bit u (sub i)) ∧
    (lt (sub j) d → ¬ bit u c → ¬ bit u (sub j)) := by
  constructor
  · intro i hi hit
    apply Classical.byContradiction
    intro miss
    exact block i hi ((s.last _ hi).2.mp miss) ((s.last c hc).1.mp hit)
  · intro hj miss
    exact (s.last _ hj).2.mpr (specified hj ((s.installed c hc).mp miss))

end Signed
#print axioms Book.payWith
#print axioms Signed.flip
#print axioms Signed.arrow
#print axioms Signed.universal
end LTF.TOP2.Price

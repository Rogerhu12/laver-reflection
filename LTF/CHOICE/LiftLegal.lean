import LTF.CHOICE.LiftValue
import LTF.CHOICE.LiftShort
import LTF.CHOICE.Extension

/-! Legality in the actual quotient extension. At a coordinate, one
common stronger old condition suffices to check any proposed conflict.
The short enumeration is used only for the domain bound. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q : X} {H : Q.Cond → Prop}
  (C : Q.Context H) {d K L : C.Universe}

def Network.Label (D : Network P) (i : X) (p : P.Cond) (n : X) :=
  ∃ z, Reads r D.image p.val z ∧ Reads r z i n

def Increasing (C : Q.Context H) (D : Network P) (π : Projection P.order Q.order)
    (i : X) :=
  ∀ p t : P.Cond, π.project H t → P.order.le t p → ∀ n, D.Label i p n →
    ∀ x, C.mem x (C.eval n) → ∃ m, D.Label i t m ∧ C.mem x (C.eval m)

def Functional (D : Network P) (i : X) :=
  ∀ p m n, D.Label i p m → D.Label i p n → m = n

theorem compatibility (inc : Increasing C D π i) (one : Functional D i)
    (typed : ∀ t, D.Values π H i C.eval t → Condition C.mem d K L t)
    (t v : C.Universe) (ht : D.Values π H i C.eval t) (hv : D.Values π H i C.eval v) :
    Compatible C.mem t v := by
  obtain ⟨n,⟨p,hp,a⟩,rfl⟩ := ht
  obtain ⟨m,⟨q,hq,b⟩,rfl⟩ := hv
  obtain ⟨z,hz,l,k⟩ := (π.filter C.gen.toFilter).meet hp hq
  rintro x y w ⟨e,he,xye⟩ ⟨f,hf,xwf⟩
  obtain ⟨u,j,g⟩ := inc p z hz l n a e he
  obtain ⟨u',j',g'⟩ := inc q z hz k m b f hf
  rw [← one z u u' j j'] at g'
  exact (typed (C.eval u) ⟨u,⟨z,hz,j⟩,rfl⟩).one x y w ⟨e,g,xye⟩ ⟨f,g',xwf⟩

theorem evaluatedBy : Evaluates Q H C.mem C.eval := ⟨C.rep,C.mem_eval⟩

theorem Assembled.unionWhenOn (a : Assembled D old tail q) (empty : Apart r old tail)
    (l : r i tail) (b : Stage D i π) (m : Reads r q i v) (gate : D.On H i) :
    IsUnion C.mem (D.Values π H i C.eval) (C.eval v) := by
  intro x
  exact (a.evaluated C.rows empty l b m C.gen.toFilter (evaluatedBy C) x).trans
    (and_iff_right gate)

theorem Assembled.legal (a : Assembled D old tail q)
    (empty : Apart r old tail) (l : r i tail) (b : Stage D i π)
    (m : Reads r q i v) (s : Sets C.mem) (reg : Regular C.mem d)
    (inc : Increasing C D π i) (one : Functional D i)
    (typed : ∀ t, D.Values π H i C.eval t → Condition C.mem d K L t)
    (small : Short C.mem d (D.Values π H i C.eval)) :
    Condition C.mem d K L (C.eval v) := by
  by_cases gate : D.On H i
  · exact Short.legal s reg (a.unionWhenOn C empty l b m gate) small typed
      (compatibility C inc one typed)
  have none (x : C.Universe) (e : C.mem x (C.eval v)) : False :=
    gate ((a.evaluated C.rows empty l b m C.gen.toFilter (evaluatedBy C) x).mp e).1
  refine ⟨fun x h => (none x h).elim,?_,?_⟩
  · rintro x y z ⟨p,h,_⟩ _
    exact (none p h).elim
  intro h _
  obtain ⟨a,f,low,_⟩ := small
  refine ⟨a,low,?_⟩
  rintro j x _ ⟨y,p,e,_⟩
  exact (none p e).elim

theorem Assembled.contains (a : Assembled D old tail q)
    (empty : Apart r old tail) (l : r i tail) (b : Stage D i π)
    (m : Reads r q i v) (gate : D.On H i) (p : P.Cond) (hp : π.project H p)
    (n : X) (e : D.Label i p n) :
    ∀ z, C.mem z (C.eval n) → C.mem z (C.eval v) :=
  fun z k => ((a.unionWhenOn C empty l b m gate) z).mpr ⟨C.eval n,⟨n,⟨p,hp,e⟩,rfl⟩,k⟩

#print axioms Assembled.legal
#print axioms Assembled.contains
end LTF.CHOICE.Lift

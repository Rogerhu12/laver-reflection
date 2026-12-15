import LTF.CHOICE.Values

/-! Objects in the extension are equivalence classes of ground names.
An arbitrary ground object may serve as a name. Only pairs whose
second component belongs to the filter can contribute members. -/
namespace LTF.CHOICE.Poset.Context
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H)

def Universe := Quotient C.setoid
def eval (a : X) : C.Universe := Quotient.mk C.setoid a

theorem rep (x : C.Universe) : ∃ a, C.eval a = x := by
  refine Quotient.inductionOn x ?_
  exact fun a => ⟨a,rfl⟩

theorem eq_eval {a b : X} : C.eval a = C.eval b ↔ P.Same H a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def mem (x y : C.Universe) : Prop :=
  Quotient.lift₂ (P.Member H)
    (fun _ _ _ _ h k => propext (C.respects h k)) x y

theorem mem_eval (a b : X) : C.mem (C.eval a) (C.eval b) ↔ P.Member H a b :=
  Iff.rfl

theorem extensional {x y : C.Universe} (k : ∀ z, C.mem z x ↔ C.mem z y) : x = y := by
  obtain ⟨a,rfl⟩ := C.rep x
  obtain ⟨b,rfl⟩ := C.rep y
  exact C.eq_eval.mpr (C.ext fun u => k (C.eval u))

theorem entries (z : C.Universe) (y : X) :
    C.mem z (C.eval y) ↔ ∃ a, ∃ p : P.Cond, H p ∧ Reads r y a p.val ∧ C.eval a = z := by
  obtain ⟨x,rfl⟩ := C.rep z
  rw [C.mem_eval]
  constructor
  · rintro ⟨p,h,a,⟨s,k,e,l⟩,u⟩
    exact ⟨a,⟨s,k⟩,C.gen.up l h,e,C.eq_eval.mpr (C.symm u)⟩
  rintro ⟨a,p,h,e,k⟩
  exact C.left (C.eq_eval.mp k) (C.fromPair h e)

theorem activeAt (x y : X) : C.mem (C.eval x) (C.eval y) ↔
    ∃ p : P.Cond, H p ∧ ∃ a, P.Active y p.val a ∧ P.Equates p.val x a := by
  rw [C.mem_eval]
  constructor
  · rintro ⟨p,h,a,k,q,t,v⟩
    obtain ⟨s,g,l,m⟩ := C.gen.meet h t
    exact ⟨s,g,a,k.mono p.property (belowOfLe l),
      v.weaken C.rows C.sep q.property (belowOfLe m)⟩
  rintro ⟨p,h,a,k,v⟩
  exact ⟨p,h,a,k,p,h,v⟩

#print axioms extensional
end LTF.CHOICE.Poset.Context

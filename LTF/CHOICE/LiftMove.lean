import LTF.CHOICE.Scope
import LTF.CHOICE.LiftLadder

/-! Moving a binary observation on ground sets from the extension
by the projected filter to the full extension. No representative of
an arbitrary set in one universe is used in the other universe. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {π : Projection P.order Q.order} {H : Q.Cond → Prop}
  {S : Base r} {cut : X}

theorem Route.stored {D : Network P} (a : Route D i π) (S : Sets r) :
    ∃ cut, Stored π cut := by
  have d : Formula r (D.Project i) := by
    intro Δ instScope p x hp hx
    exact Network.pathFormula (r := r) D.cuts (.param i) hp hx
  obtain ⟨f,_,e⟩ := S.pack d Q.base P.base
  refine ⟨f,?_⟩
  intro p x
  rw [e,and_iff_right p.property,a.cut p x]
  exact ⟨And.right,fun k => ⟨k ▸ (π.down p).property,k⟩⟩

theorem checkBound (S : Base r) (Q : Poset r) (b c : X) :
    ∃ t, (∀ x, r x b → r (Q.checkName S x) t) ∧ (∀ y, r y c → r (Q.checkName S y) t) := by
  obtain ⟨a,h⟩ := S.rows.join b c
  obtain ⟨t,m⟩ := S.collect (fun x y => Q.checkName S x = y) (Q.checkDef S) a
  have all (x : X) (l : r x a) : r (Q.checkName S x) t := by
    obtain ⟨y,u,e⟩ := m x l ⟨_,rfl⟩
    rwa [e]
  exact ⟨t,fun x l => all x ((h x).mpr (.inl l)),fun y l => all y ((h y).mpr (.inr l))⟩

private theorem observe (S : Base r) {G : P.Cond → Prop} (B : P.Context G)
    (v : B.Universe) :
    ∃ R, Formula₃ r R ∧ ∀ x y, Reads B.mem v (B.check S x) (B.check S y) ↔
      ∃ k : P.Cond, G k ∧ R x y k.val := by
  have dp : Poset.Binary B.mem (Reads B.mem v) := by
    intro Δ instScope x y hx hy
    exact TypedPure.reads (.param v) hx hy
  obtain ⟨T,d,h⟩ := B.binary dp
  let R := fun x y k => ∃ a b, P.checkName S x = a ∧ P.checkName S y = b ∧ T a b k
  refine ⟨R,?_,?_⟩
  · intro Δ instScope x y k hx hy hk
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (P.checkDef S (.wk (.wk hx)) (.wk .top))
      (.both (P.checkDef S (.wk (.wk hy)) .top)
        (d (.wk .top) .top (.wk (.wk hk))))
  intro x y
  apply (h (P.checkName S x) (P.checkName S y)).trans
  constructor
  · rintro ⟨k,m,e⟩
    exact ⟨k,m,_,_,rfl,rfl,e⟩
  rintro ⟨k,m,_,_,rfl,rfl,e⟩
  exact ⟨k,m,e⟩

private def Access (P : Poset r) (cut p k : X) :=
  r k P.base ∧ ∃ z, Reads r cut p z ∧ Reads r P.graph z k

private theorem accessFormula (P : Poset r) (cut : X) : Formula r (Access P cut) := by
  intro Δ instScope p k hp hk
  unfold Access
  apply TypedPure.both (.mem hk (.param P.base))
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param cut) (.wk hp) .top) (TypedPure.reads (.param P.graph) .top (.wk hk))

theorem move (S : Base r) (e : Stored π cut) (C : Q.Context H)
    (B : P.Context (π.project H)) (v : B.Universe) (b c : X) :
    ∃ f, ∀ x y, r x b → r y c →
      (Reads C.mem f (C.check S x) (C.check S y) ↔ Reads B.mem v (B.check S x) (B.check S y)) := by
  obtain ⟨R,d,h⟩ := observe S B v
  let T := fun p u w => ∃ x y k, r x b ∧ r y c ∧ Q.checkName S x = u ∧ Q.checkName S y = w ∧
    Access P cut p k ∧ R x y k
  have dp : Formula₃ r T := by
    intro Δ instScope p u w hp hu hw
    unfold T
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk (.wk .top)) (.param b)) (.both (.mem (.wk .top) (.param c))
      (.both (Q.checkDef S (.wk (.wk .top)) (.wk (.wk (.wk hu))))
        (.both (Q.checkDef S (.wk .top) (.wk (.wk (.wk hw))))
          (.both (accessFormula P cut (.wk (.wk (.wk hp))) .top)
            (d (.wk (.wk .top)) (.wk .top) .top)))))
  obtain ⟨t,l,k⟩ := checkBound S Q b c
  have bound (p u w : X) (a : T p u w) : r u t ∧ r w t := by
    obtain ⟨x,y,_,m,n,rfl,rfl,_⟩ := a
    exact ⟨l x m,k y n⟩
  obtain ⟨f,g⟩ := relationName C S.toSets dp t bound
  refine ⟨f,?_⟩
  intro x y mx my
  rw [g,h]
  constructor
  · rintro ⟨p,hp,_,_,⟨a,b',z,_,_,rfl,rfl,⟨mz,u,j,w⟩,k'⟩,sa,sb⟩
    rw [← (e p _).mp j] at w
    rw [C.checkInject S a x sa,C.checkInject S b' y sb] at k'
    exact ⟨⟨z,mz⟩,⟨p,hp,w⟩,k'⟩
  rintro ⟨z,⟨p,hp,w⟩,k'⟩
  exact ⟨p,hp,_,_,⟨x,y,z.val,mx,my,rfl,rfl,⟨z.property,_,(e p _).mpr rfl,w⟩,k'⟩,rfl,rfl⟩

#print axioms move
end LTF.CHOICE.Lift

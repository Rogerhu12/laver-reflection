import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSupport
import LTF.CHOICE.LiftProjection

/-! Ground data for a family of coordinate names. Each prefix forcing
is read at its own index. An image coordinate contributes exactly when
the base projection has strengthened the old condition. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r}

/-- These five graphs are individual sets of the ground model. -/
structure Network (P : Poset r) where
  image : X
  bases : X
  orders : X
  cuts : X
  gate : X

namespace Network
variable (D : Network P)

def Member (i p : X) := ∃ b, Reads r D.bases i b ∧ r p b
def Stronger (i p q : X) := ∃ g, Reads r D.orders i g ∧ Reads r g p q
def Project (i p q : X) := ∃ f, Reads r D.cuts i f ∧ Reads r f p q

def Offers (x i n : X) :=
  ∃ y z, r y P.base ∧ Reads r P.graph x y ∧ Reads r D.image y z ∧ Reads r z i n

def Source (i p n : X) :=
  ∃ x, D.Project i p x ∧ D.Offers x i n

def Live (i p n a : X) :=
  ∃ s, D.Member i s ∧ Reads r n a s ∧ D.Stronger i p s

def Merge (i p a : X) :=
  D.Member i p ∧ Reads r D.gate i p ∧ ∃ n, D.Source i p n ∧ D.Live i p n a

theorem memberFormula : Formula r D.Member := by
  intro Δ instScope i p hi hp
  unfold Member
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param D.bases) (.wk hi) .top) (.mem (.wk hp) .top)

theorem pathFormula (f : X) :
    Formula₃ r (fun i p q => ∃ g, Reads r f i g ∧ Reads r g p q) := by
  intro Δ instScope i p q hi hp hq
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk hi) .top) (TypedPure.reads .top (.wk hp) (.wk hq))

theorem offersFormula : Formula₃ r D.Offers := by
  intro Δ instScope x i n hx hi hn
  unfold Offers
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.param P.base))
    (.both (TypedPure.reads (.param P.graph) (.wk (.wk hx)) (.wk .top))
      (.both (TypedPure.reads (.param D.image) (.wk .top) .top)
        (TypedPure.reads .top (.wk (.wk hi)) (.wk (.wk hn)))))

theorem sourceFormula : Formula₃ r D.Source := by
  intro Δ instScope i p n hi hp hn
  unfold Source
  apply TypedPure.ex
  exact .both (pathFormula (r := r) D.cuts (.wk hi) (.wk hp) .top)
    (D.offersFormula .top (.wk hi) (.wk hn))

theorem pureLive {i p n a : Γ → X} (hi : SlotVar id i) (hp : SlotVar id p)
    (hn : SlotVar id n) (ha : SlotVar id a) :
    TypedPure r id (fun e => D.Live (i e) (p e) (n e) (a e)) := by
  unfold Live
  apply TypedPure.ex
  exact .both (D.memberFormula (.wk hi) .top)
    (.both (TypedPure.reads (.wk hn) (.wk ha) .top)
      (pathFormula (r := r) D.orders (.wk hi) (.wk hp) .top))

theorem mergeFormula : Formula₃ r D.Merge := by
  intro Δ instScope i p a hi hp ha
  unfold Merge
  apply TypedPure.both (D.memberFormula hi hp)
  apply TypedPure.both (TypedPure.reads (.param D.gate) hi hp)
  apply TypedPure.ex
  exact .both (D.sourceFormula (.wk hi) (.wk hp) .top)
    (D.pureLive (.wk hi) (.wk hp) .top (.wk ha))

private theorem second {q x y : X} (cl : Closed r t) (m : r q t)
    (h : Reads r q x y) : r y t := by
  obtain ⟨z,k,u,v,_,d,e⟩ := h
  exact cl _ (cl _ (cl _ m _ k) _ ((e v).mpr (.inr rfl))) _ ((d y).mpr (.inr rfl))

theorem bounded (cl : Closed r t) (im : r D.image t) (bs : r D.bases t)
    (m : D.Merge i p a) : r p t ∧ r a t := by
  obtain ⟨⟨b,d,h⟩,_,n,⟨_,_,y,z,_,_,u,v⟩,s,_,k,_⟩ := m
  exact ⟨cl _ (second cl bs d) _ h,closedSubname cl (second cl (second cl im u) v) k⟩

theorem pack (s : Sets r) (domain : X) : ∃ f, Packet r D.Merge domain f := by
  obtain ⟨t,a,b,cl⟩ := s.rows.common D.image D.bases
  exact packet s D.mergeFormula domain t (fun _ _ _ _ m => D.bounded cl a b m)

end Network
#print axioms Network.pack
end LTF.CHOICE.Lift

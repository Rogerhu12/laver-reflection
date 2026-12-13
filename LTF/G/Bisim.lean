import LTF.G.Rows

namespace LTF.G
variable {α : Type} (r : α → α → Prop)

def MatchRow (R : α → α → Prop) (x y : α) :=
  (∀ u, r u x → ∃ v, r v y ∧ R u v) ∧ (∀ v, r v y → ∃ u, r u x ∧ R u v)
def Bis (R : α → α → Prop) := ∀ x y, R x y → MatchRow r R x y
def Sim (x y : α) := ∃ q, Bis r (Reads r q) ∧ Reads r q x y

def Trim (t : α) (R : α → α → Prop) (a b : α) := r a t ∧ r b t ∧ R a b
def Chain (a b : α) := ∃ c, Sim r a c ∧ Sim r c b
def Extra (x y a b : α) := Sim r a b ∨ (a = x ∧ b = y)

/-- Only four fixed instances of raw separation are used here. -/
structure Cuts : Prop where
  diag : ∀ t, Slice r (Scan r (Trim r t Eq))
  flip : ∀ t, Slice r (Scan r (Trim r t (fun x y => Sim r y x)))
  comp : ∀ t, Slice r (Scan r (Trim r t (Chain r)))
  more : ∀ t x y, Slice r (Scan r (Trim r t (Extra r x y)))

variable {r} {R S : α → α → Prop}

theorem MatchRow.mono {x y : α} (m : MatchRow r R x y)
    (f : ∀ a b, R a b → S a b) : MatchRow r S x y := by
  constructor
  · intro u hu
    obtain ⟨v,hv,e⟩ := m.1 u hu
    exact ⟨v,hv,f u v e⟩
  · intro v hv
    obtain ⟨u,hu,e⟩ := m.2 v hv
    exact ⟨u,hu,f u v e⟩

theorem Sim.matching {x y : α} (e : Sim r x y) : MatchRow r (Sim r) x y := by
  obtain ⟨q,hq,p⟩ := e
  exact (hq x y p).mono (fun _ _ h => ⟨q,hq,h⟩)

theorem bis_local (H : Rows r) (cut : ∀ t, Slice r (Scan r (Trim r t R)))
    (b : Bis r R) {x y : α} (e : R x y) : Sim r x y := by
  obtain ⟨t,hx,hy,cl⟩ := H.common x y
  obtain ⟨q,hq⟩ := H.encode (R := Trim r t R) t (fun _ _ h => ⟨h.1,h.2.1⟩) (cut t)
  refine ⟨q,?_,(hq x y).mpr ⟨hx,hy,e⟩⟩
  intro a d p
  obtain ⟨ha,hd,h⟩ := (hq a d).mp p
  constructor
  · intro u hu
    obtain ⟨v,hv,k⟩ := (b a d h).1 u hu
    exact ⟨v,hv,(hq u v).mpr ⟨cl a ha u hu,cl d hd v hv,k⟩⟩
  · intro v hv
    obtain ⟨u,hu,k⟩ := (b a d h).2 v hv
    exact ⟨u,hu,(hq u v).mpr ⟨cl a ha u hu,cl d hd v hv,k⟩⟩

structure Level (r : α → α → Prop) : Prop extends Rows r, Cuts r

namespace Level
variable (L : Level r)
include L

theorem refl (x : α) : Sim r x x := by
  refine bis_local (R := Eq) L.toRows L.diag ?_ (Eq.refl x)
  rintro a _ rfl
  exact ⟨fun u e => ⟨u,e,rfl⟩,fun u e => ⟨u,e,rfl⟩⟩

theorem sym {x y : α} (k : Sim r x y) : Sim r y x := by
  refine bis_local (R := fun a b => Sim r b a) L.toRows L.flip ?_ k
  intro a b h
  exact ⟨h.matching.2,h.matching.1⟩

theorem trans {x y z : α} (e : Sim r x y) (f : Sim r y z) : Sim r x z := by
  refine bis_local (R := Chain r) L.toRows L.comp ?_ ⟨y,e,f⟩
  rintro a b ⟨c,i,j⟩
  constructor
  · intro u hu
    obtain ⟨v,hv,k⟩ := i.matching.1 u hu
    obtain ⟨w,hw,l⟩ := j.matching.1 v hv
    exact ⟨w,hw,v,k,l⟩
  · intro w hw
    obtain ⟨v,hv,l⟩ := j.matching.2 w hw
    obtain ⟨u,hu,k⟩ := i.matching.2 v hv
    exact ⟨u,hu,v,k,l⟩

theorem sim_iff (x y : α) : Sim r x y ↔ MatchRow r (Sim r) x y := by
  refine ⟨Sim.matching,fun k => bis_local (R := Extra r x y) L.toRows (fun t => L.more t x y) ?_
    (Or.inr ⟨rfl,rfl⟩)⟩
  intro a b e
  have m : MatchRow r (Sim r) a b := by
    rcases e with h | ⟨rfl,rfl⟩
    · exact h.matching
    · exact k
  exact m.mono (fun _ _ h => .inl h)

end Level
#check Level.sim_iff
#print axioms Level.sim_iff
#print axioms Level.trans
end LTF.G

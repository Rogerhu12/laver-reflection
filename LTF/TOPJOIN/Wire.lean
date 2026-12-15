import LTF.TOPJOIN.Mates
import LTF.TOPJOIN.Relabel

/-! A single bundle is used in both directions. In the forward
direction the new slots carry the ordered pair. In the reverse
direction they carry its first coordinate and the two intermediate
sets. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d} {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}

def Bundle (g : Graded P raw rank s) (p : Env.Finite P b)
    (f j u x y a₀ a₁ a₂ V E : M) :=
  Pinned.Image (slots g p) f j u x y ∧ presentIn p raw u x V ∧ presentIn p raw u a₀ E ∧
  Graph.Double g p u x x a₁ ∧ Graph.Double g p u x y a₂ ∧ Graph.Double g p u a₁ a₂ a₀

def Wired (f i i₀ i₁ i₂ : M) (w : Site L (finite g p) d) :=
  ∃ x y a₀ a₁ a₂ V E,
    SlotAt w i x ∧ SlotAt w i₀ a₀ ∧ SlotAt w i₁ a₁ ∧ SlotAt w i₂ a₂ ∧
    SlotAt w lower V ∧ SlotAt w graph E ∧
    Bundle g p f w.src (w.point.col (num 0)) x y a₀ a₁ a₂ V E

theorem Bundle.later (t : Bundle g p f j u x y a₀ a₁ a₂ V E)
    (lv : (slots g p).ok u V) (lg : (slots g p).ok u E)
    (l : le u v) (s₁ : lt v s) : Bundle g p f j v x y a₀ a₁ a₂ V E :=
  ⟨t.1.raise l,
    extendMember g (oldOk g lv) t.2.1 l s₁,extendMember g (oldOk g lg) t.2.2.1 l s₁,
    t.2.2.2.1.raise l s₁,t.2.2.2.2.1.raise l s₁,t.2.2.2.2.2.raise l s₁⟩

theorem Bundle.move (t : Bundle g p f j u x y a₀ a₁ a₂ V E)
    (lv : (slots g p).ok u V) (lg : (slots g p).ok u E)
    (base : le h s) (hrow : Row T h f) (r : Row T h q) (b : Compose T q j k)
    (sm : lt (T.action q u) s) :
    Bundle g p f k (T.action q u) (P.push q x) (P.push q y)
      (P.push q a₀) (P.push q a₁) (P.push q a₂) (P.push q V) (P.push q E) :=
  ⟨t.1.move (restrictedLocal g p) hrow base r b sm,
    actMember g (oldOk g lv) t.2.1 r sm,actMember g (oldOk g lg) t.2.2.1 r sm,
    t.2.2.2.1.move r sm,t.2.2.2.2.1.move r sm,t.2.2.2.2.2.move r sm⟩

theorem Wired.later (a : Wired f i i₀ i₁ i₂ w) (t : Pinned.Step n w o) :
    Wired f i i₀ i₁ i₂ o := by
  obtain ⟨x,y,a₀,a₁,a₂,V,E,h,m,v,u,k,r,b⟩ := a
  refine ⟨x,y,a₀,a₁,a₂,V,E,h.later t,m.later t,v.later t,u.later t,k.later t,r.later t,?_⟩
  rw [t.2.2]
  exact b.later k.ok r.ok (afterStep t) (o.point.front.bound (zero_le _))

theorem Wired.move (a : Wired f i i₀ i₁ i₂ w)
    (drive : Drive L (num 3) f) (e : Pinned.Move w o) :
    Wired f i i₀ i₁ i₂ o := by
  obtain ⟨x,y,a₀,a₁,a₂,V,E,h,m,v,u,k,r,b⟩ := a
  obtain ⟨j,t⟩ := motion e
  refine ⟨_,P.push j y,_,_,_,_,_,t.carry h,t.carry m,t.carry v,t.carry u,t.carry k,t.carry r,?_⟩
  rw [t.head]
  exact b.move k.ok r.ok w.point.front.base drive.row t.row t.acts t.lim

theorem Wired.keep (a : Wired f i i₀ i₁ i₂ w)
    (e : Pinned.alter (Env.edit (finite g p) d) j w o)
    (n : i ≠ j) (n₀ : i₀ ≠ j) (n₁ : i₁ ≠ j) (n₂ : i₂ ≠ j)
    (l : lower ≠ j) (b : graph ≠ j) :
    Wired f i i₀ i₁ i₂ o := by
  obtain ⟨x,y,a₀,a₁,a₂,V,E,h,m,v,u,k,r,q⟩ := a
  refine ⟨x,y,a₀,a₁,a₂,V,E,h.other e n,m.other e n₀,v.other e n₁,u.other e n₂,
    k.other e l,r.other e b,?_⟩
  rw [← e.1,← e.2.2.1]
  exact q

#print axioms Wired.move
end LTF.TOPJOIN

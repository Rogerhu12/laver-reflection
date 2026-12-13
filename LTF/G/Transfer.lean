import LTF.G.Adjacent

/-! Transfer by cutting a proposed counterexample down to an old row. -/
namespace LTF.G
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop} {i : α → β}

structure Initial (r : α → α → Prop) (s : β → β → Prop) (i : α → β) : Prop where
  inject : ∀ x y, i x = i y → x = y
  edge : ∀ x y, r x y ↔ s (i x) (i y)
  down : ∀ y z, s z (i y) → ∃ x, i x = z

namespace Initial
variable (D : Initial r s i)
include D

theorem good_iff (L : Rows r) (cut : ∀ q, Slice r (fun u => s (i u) q))
    (x : α) : W r x ↔ W s (i x) := by
  constructor
  · rintro h ⟨q,xq,f⟩
    obtain ⟨t,xt,c⟩ := L.cover x
    obtain ⟨a,ha⟩ := cut q t
    apply h
    refine ⟨a,(ha x).mpr ⟨xt,xq⟩,?_⟩
    intro u e
    obtain ⟨ut,uq⟩ := (ha u).mp e
    obtain ⟨v,vq,d⟩ := f (i u) uq
    obtain ⟨w,rfl⟩ := D.down u v d
    have wu := (D.edge w u).mpr d
    exact ⟨w,(ha w).mpr ⟨c u ut w wu,vq⟩,wu⟩
  · rintro h ⟨a,xa,f⟩
    apply h
    refine ⟨i a,(D.edge x a).mp xa,?_⟩
    intro v e
    obtain ⟨u,rfl⟩ := D.down a v e
    obtain ⟨w,wa,wu⟩ := f u ((D.edge u a).mpr e)
    exact ⟨i w,(D.edge w a).mp wa,(D.edge w u).mp wu⟩

theorem double_iff (x y p : α) :
    Double r x y p ↔ Double s (i x) (i y) (i p) := by
  constructor
  · intro h z
    constructor
    · intro e
      obtain ⟨u,rfl⟩ := D.down p z e
      exact ((h u).mp ((D.edge u p).mpr e)).imp (congrArg i) (congrArg i)
    · rintro (rfl | rfl)
      · exact (D.edge _ _).mp ((h x).mpr (.inl rfl))
      · exact (D.edge _ _).mp ((h y).mpr (.inr rfl))
  · intro h u
    refine (D.edge u p).trans ((h (i u)).trans ?_)
    exact ⟨fun e => e.imp (D.inject u x) (D.inject u y),
      fun e => e.imp (congrArg i) (congrArg i)⟩

theorem pair_up {x y p : α} (o : OP r x y p) : OP s (i x) (i y) (i p) := by
  obtain ⟨u,v,a,b,c⟩ := o
  exact ⟨i u,i v,(D.double_iff _ _ _).mp a,(D.double_iff _ _ _).mp b,
    (D.double_iff _ _ _).mp c⟩

theorem pair_down {x y : β} {p : α} (o : OP s x y (i p)) :
    ∃ a b, i a = x ∧ i b = y ∧ OP r a b p := by
  obtain ⟨u,v,d,e,f⟩ := o
  obtain ⟨c,rfl⟩ := D.down p u ((f u).mpr (.inl rfl))
  obtain ⟨t,rfl⟩ := D.down p v ((f v).mpr (.inr rfl))
  obtain ⟨a,rfl⟩ := D.down c x ((d x).mpr (.inl rfl))
  obtain ⟨b,rfl⟩ := D.down t y ((e y).mpr (.inr rfl))
  exact ⟨a,b,rfl,rfl,c,t,(D.double_iff _ _ _).mpr d,(D.double_iff _ _ _).mpr e,
    (D.double_iff _ _ _).mpr f⟩

theorem read_up {q x y : α} (k : Reads r q x y) : Reads s (i q) (i x) (i y) := by
  obtain ⟨p,e,o⟩ := k
  exact ⟨i p,(D.edge p q).mp e,D.pair_up o⟩

theorem sim_up {x y : α} (e : Sim r x y) : Sim s (i x) (i y) := by
  obtain ⟨q,b,k⟩ := e
  refine ⟨i q,?_,D.read_up k⟩
  rintro u v ⟨p,d,o⟩
  obtain ⟨t,rfl⟩ := D.down q p d
  obtain ⟨a,c,rfl,rfl,m⟩ := D.pair_down o
  have j := b a c ⟨t,(D.edge t q).mpr d,m⟩
  constructor
  · intro z h
    obtain ⟨w,rfl⟩ := D.down a z h
    obtain ⟨l,f,g⟩ := j.1 w ((D.edge w a).mpr h)
    exact ⟨i l,(D.edge l c).mp f,D.read_up g⟩
  · intro z h
    obtain ⟨w,rfl⟩ := D.down c z h
    obtain ⟨l,f,g⟩ := j.2 w ((D.edge w c).mpr h)
    exact ⟨i l,(D.edge l a).mp f,D.read_up g⟩

theorem sim_down (L : Rows r)
    (cut : ∀ q t, Slice r (Scan r (Trim r t (fun a b => Reads s q (i a) (i b)))))
    {x y : α} (e : Sim s (i x) (i y)) : Sim r x y := by
  obtain ⟨q,b,k⟩ := e
  refine bis_local (R := fun a c => Reads s q (i a) (i c)) L (cut q) ?_ k
  intro a c d
  have j := b (i a) (i c) d
  constructor
  · intro u f
    obtain ⟨z,h,g⟩ := j.1 (i u) ((D.edge u a).mp f)
    obtain ⟨v,rfl⟩ := D.down c z h
    exact ⟨v,(D.edge v c).mpr h,g⟩
  · intro v f
    obtain ⟨z,h,g⟩ := j.2 (i v) ((D.edge v c).mp f)
    obtain ⟨u,rfl⟩ := D.down a z h
    exact ⟨u,(D.edge u a).mpr h,g⟩

end Initial
#check Initial.good_iff
#check Initial.sim_down
#print axioms Initial.sim_up
#print axioms Initial.sim_down
end LTF.G

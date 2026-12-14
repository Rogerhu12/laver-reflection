import LTF.H6.LiftBag

/-!
Domain transport for a single row of a lifting certificate. The row
itself need not be marked yet. Only the member rows used by a bag
are read from the certificate.
-/
namespace LTF.H6.Names
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

private theorem lift_lt {i j : M} : lt i j ↔ lt (S i) (S j) :=
  ⟨succ_lt_succ,fun h => lt_of_lt_of_le (lt_succ_self i) (lt_succ.mp h)⟩

private theorem lift_graph_domain {i j : M} : domain (graph i) j ↔ lt (S i) j := by
  refine ⟨fun d => ?_,graph_dom⟩
  rcases inspect d with ⟨_,_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨a,e,h⟩
  · exact (graph_ne_ord e).elim
  · exact (graph_ne_bound e).elim
  · exact (graph_ne_bag e).elim
  · obtain rfl := graph_inj e
    exact h

private theorem lift_ord_domain {x y : M} (o : ∃ i k, x = ord i k)
    (b : bare x y) (j : M) : domain x j ↔ domain y (S j) := by
  rcases b with ⟨i,k,rfl,rfl⟩|⟨no,rfl⟩
  · rw [ord_iff,ord_iff]
    exact lift_lt
  · obtain ⟨i,k,rfl⟩ := o
    have low : lt i (S (S j)) := by
      rcases zero_or_succ i with rfl|⟨a,rfl⟩
      · exact zero_lt_succ _
      rcases zero_or_succ a with rfl|⟨b,rfl⟩
      · exact succ_lt_succ (zero_lt_succ _)
      · exact (no ⟨b,k,rfl⟩).elim
    exact ⟨inc,fun _ => ord_dom low⟩

theorem action_domains {c x y : M} (u : GoodLift c) (a : action c x y) (j : M) :
    domain x j ↔ domain y (S j) := by
  rcases a with ⟨o,b⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨s,t,rfl,rfl,ns,nt,p⟩
  · exact lift_ord_domain o b j
  · rw [bound_iff,bound_iff]
    exact lift_lt
  · rw [lift_graph_domain,lift_graph_domain]
    exact lift_lt
  · constructor
    · intro d
      apply lift_domain nt
      intro y hy
      obtain ⟨x,hx,m⟩ := p.2 y hy
      exact ((u x y m).2.1 j).mp (initial d (mem_bag.mpr hx))
    · intro d
      apply lift_domain ns
      intro x hx
      obtain ⟨y,hy,m⟩ := p.1 x hx
      exact ((u x y m).2.1 j).mpr (initial d (mem_bag.mpr hy))

theorem action_num {c x y : M} (a : action c x y) (k : M) :
    x = ord (num 0) k ↔ y = ord (num 0) k := by
  rcases a with ⟨_,b⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨s,t,rfl,rfl,_⟩
  · rcases b with ⟨i,l,rfl,rfl⟩|⟨_,rfl⟩
    · exact ⟨fun e => (succ_ne_zero _ (ord_inj e).1).elim,
        fun e => (succ_ne_zero _ (ord_inj e).1).elim⟩
    · exact Iff.rfl
  · exact ⟨fun e => (bound_ne_ord e).elim,fun e => (bound_ne_ord e).elim⟩
  · exact ⟨fun e => (graph_ne_ord e).elim,fun e => (graph_ne_ord e).elim⟩
  · exact ⟨fun e => (bag_ne_ord e).elim,fun e => (bag_ne_ord e).elim⟩

theorem action_is_ord {c x i k : M} (a : action c x (ord i k)) :
    ∃ j l, x = ord j l := by
  rcases a with ⟨o,_⟩|⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,_,e,_⟩
  · exact o
  · exact (bound_ne_ord e.symm).elim
  · exact (graph_ne_ord e.symm).elim
  · exact (bag_ne_ord e.symm).elim

end LTF.H6.Names

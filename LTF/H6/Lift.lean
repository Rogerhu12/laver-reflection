import LTF.H6.LiftBuild

/-! Read a unique image from any adequate cut. The graph does not
depend on a choice of cut or of a certificate. -/
namespace LTF.H6.Names
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {i j k x y z u h s : M}

theorem target_unique (a : target x y) (b : target x z) : y = z := by
  rcases a with ⟨c,f,p⟩|⟨n,rfl⟩ <;> rcases b with ⟨d,g,q⟩|⟨m,rfl⟩
  · exact lift_unique f g p q
  · exact (m (f _ _ p).1).elim
  · exact (n (g _ _ q).1).elim
  · rfl

theorem target_injective (a : target x u) (b : target y u) : x = y := by
  rcases a with ⟨c,f,p⟩|⟨n,rfl⟩ <;> rcases b with ⟨d,g,q⟩|⟨m,rfl⟩
  · exact lift_inj f g p q
  · obtain ⟨h,e⟩ := (f _ _ p).1
    exact (m ⟨_,((f _ _ p).2.1 h).mp e⟩).elim
  · obtain ⟨h,e⟩ := (g _ _ q).1
    exact (n ⟨_,((g _ _ q).2.1 h).mp e⟩).elim
  · rfl

theorem target_iff (a : target x u) (j : M) : domain x j ↔ domain u (S j) := by
  rcases a with ⟨c,f,p⟩|⟨n,rfl⟩
  · exact (f _ _ p).2.1 j
  · exact ⟨inc,fun e => (n ⟨_,e⟩).elim⟩

theorem target_domain (dx : domain x j) (e : target x y) : domain y (S j) :=
  (target_iff e j).mp dx

theorem target_num (a : target x u) (k : M) :
    x = ord (num 0) k ↔ u = ord (num 0) k := by
  rcases a with ⟨c,f,p⟩|⟨_,rfl⟩
  · exact action_num (f _ _ p).2.2 k
  · rfl

theorem target_is_ord (a : target x (ord i k)) : ∃ j l, x = ord j l := by
  rcases a with ⟨c,f,p⟩|⟨_,e⟩
  · exact action_is_ord (f _ _ p).2.2
  · exact ⟨i,k,e⟩

theorem target_ord (a : target (ord i k) u) : bare (ord i k) u := by
  rcases a with ⟨c,f,p⟩|⟨n,_⟩
  · exact action_ord (f _ _ p).2.2
  · exact (n ⟨i,ord_dom (lt_trans (lt_succ_self _) (lt_succ_self _))⟩).elim

theorem target_bound (a : target (boundary j) u) : u = boundary (S j) := by
  rcases a with ⟨c,f,p⟩|⟨n,_⟩
  · rcases (f _ _ p).2.2 with ⟨⟨_,_,e⟩,_⟩|⟨_,e,rfl⟩|⟨_,e,_⟩|⟨_,_,e,_⟩
    · exact (bound_ne_ord e).elim
    · rw [boundary_inj e]
    · exact (graph_ne_bound e.symm).elim
    · exact (bound_ne_bag e).elim
  · exact (n ⟨_,bound_dom (lt_succ_self _)⟩).elim

theorem target_graph (a : target (graph j) u) : u = graph (S j) := by
  rcases a with ⟨c,f,p⟩|⟨n,_⟩
  · rcases (f _ _ p).2.2 with ⟨⟨_,_,e⟩,_⟩|⟨_,e,_⟩|⟨_,e,rfl⟩|⟨_,_,e,_⟩
    · exact (graph_ne_ord e).elim
    · exact (graph_ne_bound e).elim
    · rw [graph_inj e]
    · exact (graph_ne_bag e).elim
  · exact (n ⟨_,graph_dom (lt_succ_self _)⟩).elim

private theorem bag_transport (a : target (bag s) u) (d : domain (bag s) h) :
    ∃ c t, GoodLift c ∧ u = bag t ∧ sends c s t := by
  rcases a with ⟨c,f,p⟩|⟨n,_⟩
  · rcases (f _ _ p).2.2 with ⟨⟨_,_,e⟩,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨b,t,e,v,_,_,w⟩
    · exact (bag_ne_ord e).elim
    · exact (bound_ne_bag e.symm).elim
    · exact (graph_ne_bag e.symm).elim
    · obtain rfl := bag_inj e
      exact ⟨c,t,f,v,w⟩
  · exact (n ⟨_,d⟩).elim

theorem target_bag (a : target (bag s) u) (d : domain (bag s) h) : ∃ t, u = bag t := by
  obtain ⟨_,t,_,e,_⟩ := bag_transport a d
  exact ⟨t,e⟩

theorem target_mem_bag (a : target (bag s) u) (d : domain (bag s) h) :
    ∀ z, mem z u ↔ ∃ x, bit s x ∧ target x z := by
  obtain ⟨c,t,f,rfl,p⟩ := bag_transport a d
  intro z
  rw [mem_bag]
  constructor
  · intro b
    obtain ⟨x,g,v⟩ := p.2 z b
    exact ⟨x,g,.inl ⟨c,f,v⟩⟩
  · rintro ⟨x,g,v⟩
    obtain ⟨w,b,m⟩ := p.1 x g
    rw [target_unique v (.inl ⟨c,f,m⟩)]
    exact b

theorem shift (i k : M) : target (ord (S (S i)) k) (ord (S (S (S i))) k) := by
  obtain ⟨z,a⟩ := target_total (ord (S (S i)) k)
  rcases target_ord a with ⟨j,l,e,rfl⟩|⟨n,_⟩
  · have g := ord_inj e
    rw [← g.1,← g.2] at a
    exact a
  · exact (n ⟨_,_,rfl⟩).elim

theorem fixes (m : mem x (ord (S (S (num 0))) (num 0))) : target x x := by
  obtain ⟨i,k,rfl,_⟩ := mem_ord.mp m
  obtain ⟨z,a⟩ := target_total (ord i k)
  rcases target_ord a with ⟨j,l,e,_⟩|⟨_,rfl⟩
  · rw [e] at m
    have t := (comparable.mp m).resolve_right (fun d => not_lt_zero _ d.2)
    exact (not_lt_of_le (add_le_add_right (add_le_add_right (zero_le j) (num 1)) (num 1)) t).elim
  · exact a

#print axioms target_unique
#print axioms target_injective
#print axioms target_iff
#print axioms target_mem_bag
end LTF.H6.Names

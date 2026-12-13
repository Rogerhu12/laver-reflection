import LTF.H6.Graph
import LTF.H6.Extensional

/-!
# What the ordinal shift preserves

Equality is transported on the entire source. Membership is transported
in both directions when the right hand object is an ordinal. Already
one singleton shows the failure on arbitrary right hand objects.
-/
namespace LTF.H6.Names
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {x y u v i j k l h : M}

theorem target_injective (a : target x u) (b : target y u) : x = y := by
  rcases a with ⟨i,k,ex,eu⟩|⟨nx,ex⟩
  · rcases b with ⟨j,l,ey,ev⟩|⟨ny,ey⟩
    · have eq := ord_inj (eu.symm.trans ev)
      rw [ex,ey,succ_inj eq.1,eq.2]
    · exact (ny ⟨S i,k,ey.trans eu⟩).elim
  · rcases b with ⟨j,l,ey,ev⟩|⟨ny,ey⟩
    · exact (nx ⟨S j,l,ex.trans ev⟩).elim
    · exact ex.trans ey.symm

theorem target_equality (a : target x u) (b : target y v) : x = y ↔ u = v := by
  constructor
  · rintro rfl
    exact target_unique a b
  · rintro rfl
    exact target_injective a b

theorem graph_equality (a : G.Reads mem (graph h) x u) (b : G.Reads mem (graph h) y v) :
    x = y ↔ u = v :=
  target_equality (graph_eq.mp a).2 (graph_eq.mp b).2

theorem graph_injective (a : G.Reads mem (graph h) x u)
    (b : G.Reads mem (graph h) y u) : x = y := (graph_equality a b).mpr rfl

private theorem early (p : ¬ ∃ a b, ord i k = ord (S (S a)) b) (j : M) :
    lt i (S (S j)) := by
  rcases zero_or_succ i with rfl|⟨a,rfl⟩
  · exact zero_lt_succ _
  rcases zero_or_succ a with rfl|⟨b,rfl⟩
  · exact succ_lt_succ (zero_lt_succ _)
  · exact (p ⟨b,k,rfl⟩).elim

private theorem late (p : ¬ ∃ a b, ord i k = ord (S (S a)) b) (j l : M) :
    ¬ mem (ord (S (S j)) l) (ord i k) := by
  intro e
  have d := early p j
  rcases comparable.mp e with t|⟨t,_⟩
  · exact lt_asymm t d
  · rw [t] at d
    exact lt_irrefl _ d

private theorem succOrder : lt (S i) (S j) ↔ lt i j := by
  refine ⟨?_,succ_lt_succ⟩
  intro t
  rcases lt_succ.mp t with h|h
  · exact lt_trans (lt_succ_self i) h
  · rw [← h]
    exact lt_succ_self _

theorem target_order (a : target (ord i k) u) (b : target (ord j l) v) :
    mem (ord i k) (ord j l) ↔ mem u v := by
  rcases a with ⟨p,q,ee,rfl⟩|⟨n,rfl⟩
  · obtain ⟨rfl,rfl⟩ := ord_inj ee
    rcases b with ⟨r,s,ff,rfl⟩|⟨n,rfl⟩
    · obtain ⟨rfl,rfl⟩ := ord_inj ff
      rw [comparable,comparable]
      exact or_congr succOrder.symm (and_congr
        ⟨fun e => congrArg S e,succ_inj⟩ Iff.rfl)
    · exact iff_of_false (late n p k) (late n (S p) k)
  · rcases b with ⟨r,s,ff,rfl⟩|⟨_,rfl⟩
    · obtain ⟨rfl,rfl⟩ := ord_inj ff
      exact iff_of_true (comparable.mpr (.inl (early n r)))
        (comparable.mpr (.inl (early n (S r))))
    · rfl

theorem target_ordinal (b : target (ord j l) v) : ∃ a c, v = ord a c := by
  rcases b with ⟨r,s,_,e⟩|⟨_,e⟩
  · exact ⟨_,_,e⟩
  · exact ⟨_,_,e.symm⟩

theorem target_member (a : target x u) (b : target (ord j l) v) :
    mem x (ord j l) ↔ mem u v := by
  by_cases o : ∃ i k, x = ord i k
  · obtain ⟨i,k,rfl⟩ := o
    exact target_order a b
  have bad : ∀ i k, ¬ mem x (ord i k) := by
    intro i k e
    obtain ⟨p,q,ex,_⟩ := mem_ord.mp e
    exact o ⟨p,q,ex⟩
  rcases a with ⟨i,k,ex,_⟩|⟨_,rfl⟩
  · exact (o ⟨_,_,ex⟩).elim
  · obtain ⟨p,q,rfl⟩ := target_ordinal b
    exact iff_of_false (bad j l) (bad p q)

theorem graph_member (a : G.Reads mem (graph h) x u)
    (b : G.Reads mem (graph h) (ord j l) v) : mem x (ord j l) ↔ mem u v :=
  target_member (graph_eq.mp a).2 (graph_eq.mp b).2

/-- Choose the singleton of the first shifted ordinal at height h.
It omits zero, hence it is fixed. Its unique element is moved. -/
theorem singleton_failure (m : M) :
    ∃ x y u, domain x (S m) ∧ domain y (S m) ∧
      G.Reads mem (graph (S m)) x u ∧ G.Reads mem (graph (S m)) y y ∧
      mem x y ∧ ¬ mem u y := by
  let x := ord (S (S (num 0 : M))) (num 0)
  let z := ord (num 0 : M) (num 0)
  let u := ord (S (S (S (num 0 : M)))) (num 0)
  have dx : domain x (S m) := ord_dom (succ_lt_succ (succ_lt_succ (zero_lt_succ m)))
  obtain ⟨y,dy,hy⟩ := doubleton dx dx
  have xy : mem x y := (hy _).mpr (.inl rfl)
  have ne : z ≠ x := by
    intro e
    have p : lt (num 0 : M) (S (S (num 0))) := zero_lt_succ _
    rw [(ord_inj e).1.symm] at p
    exact lt_irrefl _ p
  have fixed : target y y := by
    refine .inr ⟨?_,rfl⟩
    rintro ⟨a,b,e⟩
    have nz : ¬ mem z y := fun t => ((hy _).mp t).elim ne ne
    rw [e] at nz xy
    exact nz (ordinalHasZero xy)
  refine ⟨x,y,u,dx,dy,graph_eq.mpr ⟨dx,shift _ _⟩,graph_eq.mpr ⟨dy,fixed⟩,xy,?_⟩
  intro uy
  have eq : u = x := ((hy _).mp uy).elim id id
  have p : lt (S (S (num 0 : M))) (S (S (S (num 0)))) := lt_succ_self _
  rw [(ord_inj eq).1] at p
  exact lt_irrefl _ p

#print axioms graph_equality
#print axioms graph_member
#print axioms singleton_failure
end LTF.H6.Names

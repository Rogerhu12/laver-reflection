import LTF.H6.Graph
import LTF.H6.Extensional

/-!
# Equality and ordinal membership under the lifted shift

The action on ordinal blocks is unchanged. Reflection for an arbitrary
left argument also uses that the image of a nonordinal cannot be ordinal.
-/
namespace LTF.H6.Names
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {x y u v i j k l h : M}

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

theorem bare_order (a : bare (ord i k) u) (b : bare (ord j l) v) :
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

theorem bare_ordinal (b : bare (ord j l) v) : ∃ a c, v = ord a c := by
  rcases b with ⟨r,s,_,e⟩|⟨_,e⟩
  · exact ⟨_,_,e⟩
  · exact ⟨_,_,e.symm⟩

theorem target_order (a : target (ord i k) u) (b : target (ord j l) v) :
    mem (ord i k) (ord j l) ↔ mem u v :=
  bare_order (target_ord a) (target_ord b)

theorem target_ordinal (b : target (ord j l) v) : ∃ a c, v = ord a c :=
  bare_ordinal (target_ord b)

theorem target_ordinal_source (dx : domain x h) (a : target x (ord i k)) :
    ∃ j l, x = ord j l ∧ lt j (S (S h)) := by
  obtain ⟨j,l,rfl⟩ := target_is_ord a
  exact ⟨j,l,rfl,ord_iff.mp dx⟩

theorem target_member (dx : domain x h) (a : target x u) (b : target (ord j l) v) :
    mem x (ord j l) ↔ mem u v := by
  constructor
  · intro hx
    obtain ⟨i,k,rfl,_⟩ := mem_ord.mp hx
    exact (target_order a b).mp hx
  · intro hu
    obtain ⟨p,q,rfl⟩ := target_ordinal b
    obtain ⟨i,k,rfl,_⟩ := mem_ord.mp hu
    obtain ⟨r,s,rfl,_⟩ := target_ordinal_source dx a
    exact (target_order a b).mpr hu

theorem graph_member (a : G.Reads mem (graph h) x u)
    (b : G.Reads mem (graph h) (ord j l) v) : mem x (ord j l) ↔ mem u v :=
  target_member (graph_eq.mp a).1 (graph_eq.mp a).2 (graph_eq.mp b).2

#print axioms graph_equality
#print axioms graph_injective
#print axioms target_member
#print axioms graph_member

end LTF.H6.Names

import LTF.H6.Domain
import LTF.G.Rows

/-! Set-coded graphs on entire initial segments. The action is defined
on every name, including infinite ordinals, boundaries, and prior graphs.
The graph laws below do not assert transfer of arbitrary formulas. -/
namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {i k j l h x y z p : M}

theorem target_unique (a : target x y) (b : target x z) : y = z := by
  rcases a with ⟨i,k,e,rfl⟩|⟨no,rfl⟩ <;>
    rcases b with ⟨j,l,f,rfl⟩|⟨bad,rfl⟩
  · obtain ⟨q,rfl⟩ := ord_inj (e.symm.trans f)
    rw [q]
  · exact (bad ⟨_,_,e⟩).elim
  · exact (no ⟨_,_,f⟩).elim
  · rfl

theorem target_total (x : M) : ∃ y, target x y := by
  by_cases d : ∃ i k, x = ord (S (S i)) k
  · obtain ⟨i,k,e⟩ := d
    exact ⟨_,.inl ⟨i,k,e,rfl⟩⟩
  · exact ⟨x,.inr ⟨d,rfl⟩⟩

theorem target_domain (dx : domain x j) (e : target x y) : domain y (S j) := by
  rcases e with ⟨i,k,rfl,rfl⟩|⟨_,rfl⟩
  · exact ord_dom (succ_lt_succ (ord_iff.mp dx))
  · exact inc dx

theorem shift (i k : M) : target (ord (S (S i)) k) (ord (S (S (S i))) k) :=
  .inl ⟨i,k,rfl,rfl⟩

theorem fixes (m : mem x (ord (S (S (num 0))) (num 0))) : target x x := by
  refine .inr ⟨?_,rfl⟩
  rintro ⟨i,k,rfl⟩
  have a := (comparable.mp m).resolve_right (fun d => not_lt_zero _ d.2)
  exact not_lt_of_le (add_le_add_right (add_le_add_right (zero_le i) (num 1)) (num 1)) a

theorem codedOP (dx : domain x h) (dy : domain y h) :
    ∃ p, domain p h ∧ objectPair x y p := by
  obtain ⟨u,hu,r⟩ := codedDouble dx dx
  obtain ⟨v,hv,s⟩ := codedDouble dx dy
  obtain ⟨p,hp,t⟩ := codedDouble hu hv
  exact ⟨p,hp,u,v,r,s,t⟩

theorem decodeOP (e : objectPair x y p) : G.OP mem x y p := by
  obtain ⟨u,v,r,s,t⟩ := e
  exact ⟨u,v,unpackDouble r,unpackDouble s,unpackDouble t⟩

theorem graph_total (d : domain x j) (e : target x y) :
    ∃ p, mem p (graph j) ∧ objectPair x y p := by
  obtain ⟨p,dp,t⟩ := codedOP (inc d) (target_domain d e)
  exact ⟨p,mem_graph.mpr ⟨dp,x,y,d,e,t⟩,t⟩

theorem graph_eq : G.Reads mem (graph j) x y ↔ domain x j ∧ target x y := by
  constructor
  · rintro ⟨p,hp,read⟩
    obtain ⟨_,u,v,d,e,t⟩ := mem_graph.mp hp
    obtain ⟨rfl,rfl⟩ := G.op_unique read (decodeOP t)
    exact ⟨d,e⟩
  · rintro ⟨d,e⟩
    obtain ⟨p,hp,t⟩ := graph_total d e
    exact ⟨p,hp,decodeOP t⟩

theorem graph_inhabited (j : M) : ∃ z, mem z (graph j) := by
  obtain ⟨y,e⟩ := target_total (ord (num 0 : M) (num 0))
  obtain ⟨p,hp,_⟩ := graph_total (finite_dom _ j) e
  exact ⟨p,hp⟩

theorem graph_misses_zero (j : M) : ¬ mem (ord (num 0) (num 0)) (graph j) := by
  intro bad
  obtain ⟨_,x,y,_,_,t⟩ := mem_graph.mp bad
  obtain ⟨u,v,_,_,w⟩ := decodeOP t
  obtain ⟨i,k,_,l|⟨_,l⟩⟩ := mem_ord.mp ((w u).mpr (.inl rfl))
  · exact not_lt_zero i l
  · exact not_lt_zero k l

private theorem aboveFinite {u v w : M} (r : finiteRow u v w)
    (d : ¬ ∃ n, u = ord (num 0) n) :
    lt u w ∧ ¬ ∃ n, w = ord (num 0) n := by
  rcases r with ⟨k,_,p⟩|⟨s,rfl,p⟩
  · obtain ⟨i,l,e,t⟩ := (p u).mpr (.inl rfl)
    have q := (t.resolve_left (not_lt_zero _)).1
    exact (d ⟨l,q ▸ e⟩).elim
  · refine ⟨lt_trans (bit_lt ((p u).mpr (.inl rfl))) ?_,?_⟩
    · apply lt_trans _ (fst_lt_pair _ _)
      exact lt_succ.mpr (le_mul_of_pos_left zero_lt_two _)
    · rintro ⟨_,e⟩
      exact bag_ne_ord e

theorem graph_unbounded (j s : M) : ∃ p, mem p (graph j) ∧ lt s p := by
  let u := ord (S (num 0)) s
  have d : domain u j := ord_dom (succ_lt_succ (zero_lt_succ _))
  have non : ¬ ∃ n, u = ord (num 0) n := by
    rintro ⟨n,e⟩
    exact succ_ne_zero _ (ord_inj e).1
  obtain ⟨y,e⟩ := target_total u
  obtain ⟨p,hp,a,b,r,_,t⟩ := graph_total d e
  obtain ⟨l,q⟩ := aboveFinite r non
  exact ⟨p,hp,lt_trans (snd_lt_pair _ _) (lt_trans l (aboveFinite t q).1)⟩

theorem graph_ext (p : ∀ z, mem z (graph i) ↔ mem z (graph j)) : i = j := by
  have same (a b : M) : G.Reads mem (graph i) a b ↔ G.Reads mem (graph j) a b :=
    exists_congr fun z => and_congr (p z) Iff.rfl
  have q (k : M) : lt k i ↔ lt k j := by
    obtain ⟨y,e⟩ := target_total (boundary k)
    simpa only [graph_eq,bound_iff,e,and_true] using same (boundary k) y
  exact le_antisymm (le_of_not_lt (fun d => lt_irrefl _ ((q j).mp d)))
    (le_of_not_lt (fun d => lt_irrefl _ ((q i).mpr d)))

theorem graph_not_bag (j s : M) : ¬ (∀ z, mem z (graph j) ↔ mem z (bag s)) := by
  intro e
  obtain ⟨p,hp,l⟩ := graph_unbounded j s
  exact lt_asymm l (bit_lt (mem_bag.mp ((e p).mp hp)))

theorem graph_not_bound (j i : M) : ¬ (∀ z, mem z (graph j) ↔ mem z (boundary i)) :=
  fun e => graph_misses_zero j ((e _).mpr (mem_bound.mpr (finite_dom _ _)))

#print axioms graph_eq
#print axioms graph_unbounded
end LTF.H6.Names

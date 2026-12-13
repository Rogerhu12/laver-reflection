import LTF.H6.Graph
import LTF.G.Rows

namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {i k j l h x y s t : M}

theorem irrefl_ord (i k : M) : ¬ mem (ord i k) (ord i k) := by
  intro e
  exact (comparable.mp e).elim (lt_irrefl _) (fun d => lt_irrefl _ d.2)

theorem lex (i k j l : M) :
    ord i k = ord j l ∨ mem (ord i k) (ord j l) ∨ mem (ord j l) (ord i k) := by
  rcases lt_trichotomy i j with p|rfl|p
  · exact .inr (.inl (comparable.mpr (.inl p)))
  · rcases lt_trichotomy k l with p|rfl|p
    · exact .inr (.inl (comparable.mpr (.inr ⟨rfl,p⟩)))
    · exact .inl rfl
    · exact .inr (.inr (comparable.mpr (.inr ⟨rfl,p⟩)))
  · exact .inr (.inr (comparable.mpr (.inl p)))

theorem transOrd (e : mem x (ord i k)) (d : mem y x) : mem y (ord i k) := by
  obtain ⟨a,b,rfl,p⟩ := mem_ord.mp e
  obtain ⟨c,f,rfl,q⟩ := mem_ord.mp d
  apply comparable.mpr
  rcases p with p|⟨rfl,p⟩
  · exact .inl (lt_of_le_of_lt (Or.imp_right (fun z => z.1) q) p)
  rcases q with q|⟨rfl,q⟩
  · exact .inl q
  exact .inr ⟨rfl,lt_trans q p⟩

theorem zeroEmpty (x : M) : ¬ mem x (ord (num 0) (num 0)) := by
  intro e
  obtain ⟨i,k,_,p⟩ := mem_ord.mp e
  exact p.elim (not_lt_zero _) (fun d => not_lt_zero _ d.2)

theorem ordinalHasZero (e : mem x (ord i k)) : mem (ord (num 0) (num 0)) (ord i k) := by
  obtain ⟨j,l,_,p⟩ := mem_ord.mp e
  apply comparable.mpr
  rcases p with p|⟨rfl,p⟩
  · exact .inl (lt_of_le_of_lt (zero_le _) p)
  rcases zero_le j with q|q
  · exact .inl q
  exact .inr ⟨q,lt_of_le_of_lt (zero_le _) p⟩

theorem separates (h : M) :
    ∃ y, domain y h ∧ mem (ord (num 0) (num 1)) y ∧ ¬ mem (ord (num 0) (num 0)) y := by
  obtain ⟨y,d,p⟩ := doubleton (finite_dom (num 1) h) (finite_dom (num 1) h)
  refine ⟨y,d,(p _).mpr (.inl rfl),fun e => ?_⟩
  have eq := (ord_inj ((p _).mp e |>.elim id id)).2
  exact lt_irrefl _ (eq ▸ (zero_lt_one (M := M)) : lt (num 1) (num 1))

theorem notOrdinal (h i k : M) : ¬ (∀ z, mem z (boundary h) ↔ mem z (ord i k)) := by
  intro eq
  obtain ⟨y,d,p,q⟩ := separates h
  obtain ⟨a,b,rfl,_⟩ := mem_ord.mp ((eq y).mp (mem_bound.mpr d))
  exact q (ordinalHasZero p)

theorem notBag (h s : M) : ¬ (∀ z, mem z (boundary h) ↔ mem z (bag s)) := by
  intro eq
  have d := (eq _).mp (mem_bound.mpr (finite_dom s h))
  exact lt_asymm (bit_lt (mem_bag.mp d)) (snd_lt_pair _ _)

theorem boundary_ext (p : ∀ z, mem z (boundary i) ↔ mem z (boundary j)) : i = j := by
  have q (k) : lt k i ↔ lt k j := by
    simpa only [mem_bound,bound_iff] using p (boundary k)
  rcases lt_trichotomy i j with d|d|d
  · exact (lt_irrefl _ ((q i).mpr d)).elim
  · exact d
  · exact (lt_irrefl _ ((q j).mp d)).elim

theorem bag_ext (u : normal s) (v : normal t)
    (p : ∀ z, mem z (bag s) ↔ mem z (bag t)) : s = t := by
  have q (z) := mem_bag.symm.trans ((p z).trans mem_bag)
  rcases lt_trichotomy s t with d|d|d
  · exact (v.2 s d q).elim
  · exact d
  · exact (u.2 t d (fun z => (q z).symm)).elim

theorem graph_not_ord (j i k : M) : ¬ (∀ z, mem z (graph j) ↔ mem z (ord i k)) := by
  intro eq
  obtain ⟨u,e⟩ := graph_inhabited j
  exact graph_misses_zero j ((eq _).mpr (ordinalHasZero ((eq u).mp e)))

theorem extensional (dx : domain x h) (dy : domain y h)
    (p : ∀ z, mem z x ↔ mem z y) : x = y := by
  rcases inspect dx with ⟨i,k,rfl,_⟩|⟨i,rfl,_⟩|⟨s,rfl,u,_⟩|⟨m,rfl,_⟩ <;>
    rcases inspect dy with ⟨j,l,rfl,_⟩|⟨j,rfl,_⟩|⟨t,rfl,v,_⟩|⟨n,rfl,_⟩
  · rcases lex i k j l with d|d|d
    · exact d
    · exact (irrefl_ord _ _ ((p _).mpr d)).elim
    · exact (irrefl_ord _ _ ((p _).mp d)).elim
  · exact (notOrdinal j i k (fun z => (p z).symm)).elim
  · exact (v.1 ⟨i,k,fun z => mem_bag.symm.trans (((p z).symm).trans mem_ord)⟩).elim
  · exact (graph_not_ord n i k (fun z => (p z).symm)).elim
  · exact (notOrdinal i j l p).elim
  · exact congrArg boundary (boundary_ext p)
  · exact (notBag i t p).elim
  · exact (graph_not_bound n i (fun z => (p z).symm)).elim
  · exact (u.1 ⟨j,l,fun z => mem_bag.symm.trans ((p z).trans mem_ord)⟩).elim
  · exact (notBag j s (fun z => (p z).symm)).elim
  · exact congrArg bag (bag_ext u v p)
  · exact (graph_not_bag n s (fun z => (p z).symm)).elim
  · exact (graph_not_ord m j l p).elim
  · exact (graph_not_bound m j p).elim
  · exact (graph_not_bag m t p).elim
  · exact congrArg graph (graph_ext p)

theorem orderedPair (dx : domain x h) (dy : domain y h) :
    ∃ p, domain p h ∧ G.OP mem x y p := by
  obtain ⟨u,du,a⟩ := doubleton dx dx
  obtain ⟨v,dv,b⟩ := doubleton dx dy
  obtain ⟨p,dp,c⟩ := doubleton du dv
  exact ⟨p,dp,u,v,a,b,c⟩

namespace Code
variable {n : Nat}

def extF (h : Term n) : Form n :=
  .all (.all (.imp (domF (.var 1) h.lift.lift)
    (.imp (domF (.var 0) h.lift.lift)
      (.imp (.all (.imp (domF (.var 0) h.lift.lift.lift)
        (.iff (memF (.var 0) (.var 2)) (memF (.var 0) (.var 1)))))
        (.eq (.var 1) (.var 0))))))

theorem extensionalPA (h : Term n) : Proof [] (extF h) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [extF,sat,sat_dom,sat_mem,sat_iff,val,val_lift]
  intro b a db da p
  exact extensional db da (fun z => ⟨fun e => (p z (initial db e)).mp e,
    fun e => (p z (initial da e)).mpr e⟩)

def pairF (h : Term n) : Form n :=
  .all (.all (.imp (domF (.var 1) h.lift.lift)
    (.imp (domF (.var 0) h.lift.lift)
      (.ex (.and (domF (.var 0) h.lift.lift.lift)
        (.all (.iff (memF (.var 0) (.var 1))
          (alt (.eq (.var 0) (.var 3)) (.eq (.var 0) (.var 2))))))))))

theorem pairingPA (h : Term n) : Proof [] (pairF h) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [pairF,sat,sat_dom,sat_mem,sat_iff,sat_ex,sat_and,sat_alt,val,val_lift]
  exact fun _ _ db da => doubleton db da

#print axioms extensionalPA
#print axioms pairingPA
#print axioms orderedPair
end Code
end LTF.H6.Names

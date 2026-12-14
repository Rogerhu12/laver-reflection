import LTF.H6.Domain

/-!
# Agreement between finite certificates for the lift

A certificate only has to supply the rows it visits. Agreement therefore
has to be shown for two possibly different certificates. We minimize
disagreement in the source for functionality and in the image for
injectivity. Both descents use the same comparison of normal rows.
-/
namespace LTF.H6.Names
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {c d x y z s t i k : M}

theorem bit_below_label (b : bit s x) : lt x (bag s) := by
  apply lt_trans (bit_lt b)
  apply lt_trans _ (fst_lt_pair _ _)
  exact lt_succ.mpr (le_mul_of_pos_left zero_lt_two _)

theorem action_ord (a : action c (ord i k) y) : bare (ord i k) y := by
  rcases a with ⟨_,b⟩|⟨j,e,_⟩|⟨j,e,_⟩|⟨s,t,e,_⟩
  · exact b
  · exact (bound_ne_ord e.symm).elim
  · exact (graph_ne_ord e.symm).elim
  · exact (bag_ne_ord e.symm).elim

private theorem shiftFunctional (a : bare x y) (b : bare x z) : y = z := by
  rcases a with ⟨i,k,e,rfl⟩|⟨no,rfl⟩ <;>
    rcases b with ⟨j,l,f,rfl⟩|⟨bad,rfl⟩
  · obtain ⟨q,rfl⟩ := ord_inj (e.symm.trans f)
    rw [q]
  · exact (bad ⟨_,_,e⟩).elim
  · exact (no ⟨_,_,f⟩).elim
  · rfl

private theorem shiftInjective (a : bare x z) (b : bare y z) : x = y := by
  rcases a with ⟨i,k,ex,eu⟩|⟨nx,ex⟩
  · rcases b with ⟨j,l,ey,ev⟩|⟨ny,ey⟩
    · have eq := ord_inj (eu.symm.trans ev)
      rw [ex,ey,succ_inj eq.1,eq.2]
    · exact (ny ⟨S i,k,ey.trans eu⟩).elim
  · rcases b with ⟨j,l,ey,ev⟩|⟨ny,ey⟩
    · exact (nx ⟨S j,l,ex.trans ev⟩).elim
    · exact ex.trans ey.symm

private def covers (R : M → M → Prop) (s t : M) :=
  (∀ x, bit s x → ∃ y, bit t y ∧ R x y) ∧
  (∀ y, bit t y → ∃ x, bit s x ∧ R x y)

/-- Reversing both relations gives the corresponding statement for preimages. -/
private theorem compareRows {u : M} (R Q : M → M → Prop)
    (nt : normal t) (nu : normal u) (a : covers R s t) (b : covers Q s u)
    (ih : ∀ w p q, lt w (bag s) → R w p → Q w q → p = q) :
    bag t = bag u := by
  have eq (p : M) : bit t p ↔ bit u p := by
    constructor
    · intro hp
      obtain ⟨w,hw,r⟩ := a.2 p hp
      obtain ⟨q,hq,f⟩ := b.1 w hw
      rw [ih w p q (bit_below_label hw) r f]
      exact hq
    · intro hp
      obtain ⟨w,hw,f⟩ := b.2 p hp
      obtain ⟨q,hq,r⟩ := a.1 w hw
      rw [← ih w q p (bit_below_label hw) r f]
      exact hq
  rcases lt_trichotomy t u with d|d|d
  · exact (nu.2 t d eq).elim
  · rw [d]
  · exact (nt.2 u d (fun p => (eq p).symm)).elim

private theorem forwardStep (a : action c x y) (b : action d x z)
    (ih : ∀ w p q, lt w x → mark c w p → mark d w q → p = q) : y = z := by
  rcases a with ⟨⟨i,k,rfl⟩,r⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨s,t,rfl,rfl,_,nt,r⟩
  · exact shiftFunctional r (action_ord b)
  · rcases b with ⟨⟨j,k,e⟩,_⟩|⟨j,e,rfl⟩|⟨j,e,_⟩|⟨s,t,e,_⟩
    · exact (bound_ne_ord e).elim
    · rw [boundary_inj e]
    · exact (graph_ne_bound e.symm).elim
    · exact (bound_ne_bag e).elim
  · rcases b with ⟨⟨j,k,e⟩,_⟩|⟨j,e,_⟩|⟨j,e,rfl⟩|⟨s,t,e,_⟩
    · exact (graph_ne_ord e).elim
    · exact (graph_ne_bound e).elim
    · rw [graph_inj e]
    · exact (graph_ne_bag e).elim
  · rcases b with ⟨⟨j,k,e⟩,_⟩|⟨j,e,_⟩|⟨j,e,_⟩|⟨v,u,e,rfl,_,nu,f⟩
    · exact (bag_ne_ord e).elim
    · exact (bound_ne_bag e.symm).elim
    · exact (graph_ne_bag e.symm).elim
    · rw [bag_inj e] at ih r
      exact compareRows (s := v) (mark c) (mark d) nt nu r f ih

/-- The four cases can also be read off the tag of the output. -/
private theorem byImage (a : action c x z) :
    ((∃ i k, z = ord i k) ∧ bare x z) ∨
    (∃ j, x = boundary j ∧ z = boundary (S j)) ∨
    (∃ j, x = graph j ∧ z = graph (S j)) ∨
    ∃ s t, x = bag s ∧ z = bag t ∧ normal s ∧ normal t ∧ sends c s t := by
  rcases a with ⟨⟨i,k,e⟩,b⟩|r
  · refine .inl ⟨?_,b⟩
    rcases b with ⟨j,l,_,w⟩|⟨_,w⟩
    · exact ⟨_,_,w⟩
    · exact ⟨i,k,w.symm.trans e⟩
  · exact .inr r

private theorem backwardStep (a : action c x z) (b : action d y z)
    (ih : ∀ w p q, lt w z → mark c p w → mark d q w → p = q) : x = y := by
  rcases byImage a with ⟨⟨i,k,rfl⟩,r⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨s,t,rfl,rfl,ns,_,r⟩
  · rcases byImage b with ⟨_,f⟩|⟨j,_,e⟩|⟨j,_,e⟩|⟨u,v,_,e,_⟩
    · exact shiftInjective r f
    · exact (bound_ne_ord e.symm).elim
    · exact (graph_ne_ord e.symm).elim
    · exact (bag_ne_ord e.symm).elim
  · rcases byImage b with ⟨⟨j,k,e⟩,_⟩|⟨j,rfl,e⟩|⟨j,_,e⟩|⟨u,v,_,e,_⟩
    · exact (bound_ne_ord e).elim
    · rw [succ_inj (boundary_inj e)]
    · exact (graph_ne_bound e.symm).elim
    · exact (bound_ne_bag e).elim
  · rcases byImage b with ⟨⟨j,k,e⟩,_⟩|⟨j,_,e⟩|⟨j,rfl,e⟩|⟨u,v,_,e,_⟩
    · exact (graph_ne_ord e).elim
    · exact (graph_ne_bound e).elim
    · rw [succ_inj (graph_inj e)]
    · exact (graph_ne_bag e).elim
  · rcases byImage b with ⟨⟨j,k,e⟩,_⟩|⟨j,_,e⟩|⟨j,_,e⟩|⟨u,v,rfl,e,nu,_,f⟩
    · exact (bag_ne_ord e).elim
    · exact (bound_ne_bag e.symm).elim
    · exact (graph_ne_bag e.symm).elim
    · rw [bag_inj e] at ih r
      exact compareRows (s := v) (fun w p => mark c p w) (fun w p => mark d p w)
        ns nu ⟨r.2,r.1⟩ ⟨f.2,f.1⟩ ih

theorem lift_unique (u : GoodLift c) (v : GoodLift d)
    (a : mark c x y) (b : mark d x z) : y = z := by
  let P := fun w => ∃ p q, mark c w p ∧ mark d w q ∧ ¬ p = q
  have hp : Definable P := by
    unfold P mark bit pair S
    definable
  apply Classical.byContradiction
  intro ne
  obtain ⟨w,⟨p,q,r,f,h⟩,small⟩ := least hp x ⟨y,z,a,b,ne⟩
  apply h
  apply forwardStep (u w p r).2.2 (v w q f).2.2
  intro t i j ht m₁ m₂
  exact Classical.byContradiction fun n => small t ht ⟨i,j,m₁,m₂,n⟩

theorem lift_inj (u : GoodLift c) (v : GoodLift d)
    (a : mark c x z) (b : mark d y z) : x = y := by
  let P := fun w => ∃ p q, mark c p w ∧ mark d q w ∧ ¬ p = q
  have hp : Definable P := by
    unfold P mark bit pair S
    definable
  apply Classical.byContradiction
  intro ne
  obtain ⟨w,⟨p,q,r,f,h⟩,small⟩ := least hp z ⟨x,y,a,b,ne⟩
  apply h
  apply backwardStep (u p w r).2.2 (v q w f).2.2
  intro t i j ht m₁ m₂
  exact Classical.byContradiction fun n => small t ht ⟨i,j,m₁,m₂,n⟩

#print axioms lift_unique
#print axioms lift_inj

end LTF.H6.Names

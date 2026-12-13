import LTF.H6.Transport

/-!
# Bounds supplied by actual arithmetic codes of pairs

The inequality for projections is strict even if normalization
replaced a row by a finite ordinal. Consequently no internally finite
set of pairs can have an unbounded row.
-/
namespace LTF.H6.FiniteGraph
open LTF.A.Model
open LTF.B.ArithGraph (Doubleton Pair Entry)
open LTF.H6.Names (bag ord mem domain)
variable {M : Type} [Ops M] [IsPA M] {h b : M} {x y w f : Obj h}

def FiniteName (t : M) := (∃ k, t = ord (num 0) k) ∨ ∃ c, t = bag c

theorem finite_lt (d : FiniteName w.val) (e : rel y w) : lt y.val w.val := by
  change mem y.val w.val at e
  rcases d with ⟨k,eq⟩|⟨c,eq⟩
  · rw [eq] at e
    have e := (History.below y.val k).mp e
    obtain ⟨j,hj,ey⟩ := e
    rw [eq,ey,History.beta,Names.numeral_label,Names.numeral_label]
    exact mul_lt_mul_of_pos_left
      (succ_lt_succ (mul_lt_mul_of_pos_left hj zero_lt_two)) (two_pow_pos _)
  · rw [eq,Names.mem_bag] at e
    rw [eq]
    apply lt_trans (Names.bit_lt e)
    apply lt_trans _ (fst_lt_pair _ _)
    exact lt_succ.mpr (le_mul_of_pos_left zero_lt_two _)

theorem finite_double (d : Doubleton rel w x y) : FiniteName w.val := by
  obtain ⟨v,dv,read⟩ := Names.codedDouble x.property y.property
  have eq := Names.extensional w.property dv
    (fun z => (rawDouble d z).trans (Names.unpackDouble read z).symm)
  rw [eq]
  rcases read with ⟨k,e,_⟩|⟨s,e,_⟩
  · exact .inl ⟨_,e⟩
  · exact .inr ⟨_,e⟩

theorem pair_lt (p : Pair rel w x y) : lt x.val w.val ∧ lt y.val w.val := by
  obtain ⟨u,v,_,d,q⟩ := p
  have vw : lt v.val w.val := finite_lt (finite_double q) ((q _).mpr (.inr rfl))
  have xv : lt x.val v.val := finite_lt (finite_double d) ((d _).mpr (.inl rfl))
  have yv : lt y.val v.val := finite_lt (finite_double d) ((d _).mpr (.inr rfl))
  exact ⟨lt_trans xv vw,lt_trans yv vw⟩

theorem read_lt (d : FiniteName f.val) (e : Entry rel f x y) :
    lt x.val f.val ∧ lt y.val f.val := by
  obtain ⟨p,hp,pair⟩ := e
  have pf := finite_lt d hp
  exact ⟨lt_trans (pair_lt pair).1 pf,lt_trans (pair_lt pair).2 pf⟩

theorem mask_lt (eq : f.val = bag b) (e : Entry rel f x y) :
    lt x.val b ∧ lt y.val b := by
  obtain ⟨p,hp,pair⟩ := e
  change mem p.val f.val at hp
  rw [eq,Names.mem_bag] at hp
  have pb := Names.bit_lt hp
  exact ⟨lt_trans (pair_lt pair).1 pb,lt_trans (pair_lt pair).2 pb⟩

#print axioms read_lt
#print axioms mask_lt
end LTF.H6.FiniteGraph

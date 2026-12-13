import LTF.H.WriteTerm
import LTF.H.EvalSound
import LTF.A.Coherent

/-! # From a coherent truth table to the independent rows

Both bit values are written. A negative query at a binder is justified
by correctness of *every* earlier answer for the same body and assignment.
The induction ranges over internal codes of formulas. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {B c n D s u a p v : M}

private def Writes (B c n D s u p : M) :=
  lt p D → ∀ a, lt a D → mark s p a →
    ∀ v, BitResult v (mark u p a) → Seen B c n 2 [a,p,v]

omit [IsPA M] in
private theorem writes_def (B c n D s u : M) : Definable (Writes B c n D s u) := by
  unfold Definable Writes BitResult Seen pack
  simp only [List.foldr]
  have dd := digit_def B c
  repeat' first
    | apply dp_mark | apply app₂ dd
    | apply dp_eq | apply dp_lt | apply dp_all | apply dp_imp | apply dp_iff
    | apply dp_and | apply dp_or | apply dp_ex
    | apply dt_var | apply dt_const | apply dt_pair

private theorem noBit (P : Prop) (h : ¬ P) : BitResult (num 0 : M) P :=
  ⟨.inl rfl,iff_of_false (fun e => Nat.zero_ne_one (num_inj.mp e)) h⟩

private theorem chooseBit (P : Prop) : ∃ v : M, BitResult v P := by
  by_cases h : P
  · exact ⟨num 1,.inr rfl,iff_of_true rfl h⟩
  · exact ⟨num 0,noBit P h⟩

private theorem children {y l : M} (run : Run B c n) (acc : Accurate D D s u)
    (hy : lt y D) (wr : Writes B c n D s u y) (ready : Ready D s a y l) :
    (∀ i, lt i l → Seen B c n 2 [pair i a,y,num 1] ∨ Seen B c n 2 [pair i a,y,num 0]) ∧
    (∀ i, lt i l → (mark u y (pair i a) ↔ Seen B c n 2 [pair i a,y,num 1])) := by
  constructor
  · intro i hi
    obtain ⟨hai,hsi⟩ := ready i (lt_succ.mpr (.inl hi))
    by_cases h : mark u y (pair i a)
    · exact .inl (wr hy _ hai hsi _ ⟨.inr rfl,iff_of_true rfl h⟩)
    · exact .inr (wr hy _ hai hsi _ (noBit _ h))
  · intro i hi
    obtain ⟨hai,hsi⟩ := ready i (lt_succ.mpr (.inl hi))
    exact ⟨fun h => wr hy _ hai hsi _ ⟨.inr rfl,iff_of_true rfl h⟩,
      fun h => (run.correct acc hai hy hsi h).2.mp rfl⟩

private theorem write_step (sat : Saturated B c n) (run : Run B c n) (fit : Room B D)
    (acc : Accurate D D s u) (p : M)
    (ih : ∀ x, lt x p → Writes B c n D s u x) : Writes B c n D s u p := by
  intro hp a ha hs v hv
  refine sat _ (fit.triple (by decide : 2 < 3) ha hp (.inr hv.1))
    (.inr (.inr (.inl ⟨a,p,v,rfl,?_⟩)))
  have st := (acc p a hp hp ha).1.mp hs
  rcases st with ⟨rfl,_⟩ | ⟨x,y,rfl,z,w,hz,hw,_⟩ | ⟨x,y,rfl,z,w,hz,hw,_⟩ |
    ⟨x,y,rfl,hx,hy,_⟩ | ⟨x,y,rfl,hx,hy,_⟩ |
    ⟨x,y,rfl,l,hl,ready,_⟩ | ⟨x,y,rfl,l,hl,ready,_⟩
  · exact .inl ⟨rfl,hv.1.resolve_right (fun e => ((acc.closed a ha).1 hp).2.mp (hv.2.mp e))⟩
  · have eq := ((acc.atomic ha z w hz hw).1 hp).2
    exact .inr (.inl ⟨x,y,z,w,.inl ⟨sat.term fit ha hz,sat.term fit ha hw,
      .inl ⟨rfl,hv.1,hv.2.trans eq⟩⟩⟩)
  · have eq := ((acc.atomic ha z w hz hw).2 hp).2
    exact .inr (.inl ⟨x,y,z,w,.inl ⟨sat.term fit ha hz,sat.term fit ha hw,
      .inr ⟨rfl,hv.1,hv.2.trans eq⟩⟩⟩)
  · obtain ⟨z,bz⟩ := chooseBit (M := M) (mark u x a)
    obtain ⟨w,bw⟩ := chooseBit (M := M) (mark u y a)
    have eq := ((acc.binary ha hx hy).1 hp).2
    exact .inr (.inl ⟨x,y,z,w,.inr ⟨ih x (node_left ..) (lt_trans (node_left ..) hp) a ha hx z bz,
      ih y (node_right ..) (lt_trans (node_right ..) hp) a ha hy w bw,
      .inl ⟨rfl,hv.1,hv.2.trans (eq.trans (imp_congr bz.2.symm bw.2.symm))⟩⟩⟩)
  · obtain ⟨z,bz⟩ := chooseBit (M := M) (mark u x a)
    obtain ⟨w,bw⟩ := chooseBit (M := M) (mark u y a)
    have eq := ((acc.binary ha hx hy).2 hp).2
    exact .inr (.inl ⟨x,y,z,w,.inr ⟨ih x (node_left ..) (lt_trans (node_left ..) hp) a ha hx z bz,
      ih y (node_right ..) (lt_trans (node_right ..) hp) a ha hy w bw,
      .inr ⟨rfl,hv.1,hv.2.trans (eq.trans (and_congr bz.2.symm bw.2.symm))⟩⟩⟩)
  · obtain ⟨all,yes⟩ := children run acc (lt_trans (node_right ..) hp) (ih y (node_right ..)) ready
    have eq := ((acc.binder ha l hl ready).1 hp).2
    refine .inr (.inr ⟨x,y,l,sat.term fit ha hl,all,.inl ⟨rfl,hv.1,hv.2.trans (eq.trans ?_)⟩⟩)
    exact ⟨fun h i hi => (yes i hi).mp (h i hi),fun h i hi => (yes i hi).mpr (h i hi)⟩
  · obtain ⟨all,yes⟩ := children run acc (lt_trans (node_right ..) hp) (ih y (node_right ..)) ready
    have eq := ((acc.binder ha l hl ready).2 hp).2
    refine .inr (.inr ⟨x,y,l,sat.term fit ha hl,all,.inr ⟨rfl,hv.1,hv.2.trans (eq.trans ?_)⟩⟩)
    exact exists_congr fun i => and_congr_right (yes i)

theorem Saturated.matrix (sat : Saturated B c n) (run : Run B c n) (fit : Room B D)
    (acc : Accurate D D s u) (hp : lt p D) (ha : lt a D)
    (hs : mark s p a) (hv : BitResult v (mark u p a)) : Seen B c n 2 [a,p,v] :=
  strong_induction_on p (writes_def B c n D s u) (write_step sat run fit acc) hp a ha hs v hv

end LTF.H

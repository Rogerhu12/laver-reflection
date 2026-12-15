import LTF.TOPQUOT.Labels

/-! The inductive row contains all internal naturals. Its other
members need not be natural. Only the natural labels are used for
arithmetic and for the tests of bounded quantifiers. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.B.ArithGraph (InOmega AtMost AddGraph MulGraph PowGraph)
namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k u v : M}

theorem bankInductive : G.InductiveSet L.world.mem (L.bank A) := by
  refine ⟨⟨L.label A.zero,(L.bankMem A _).mpr ⟨_,A.start,L.zeroRetained A,rfl⟩,
    L.emptyLabel A⟩,?_⟩
  intro x hx
  obtain ⟨i,ni,hi,rfl⟩ := (L.bankMem A x).mp hx
  exact ⟨_,(L.bankMem A _).mpr ⟨_,A.next i ni,L.succRetained A ni hi,rfl⟩,L.succLabel A ni hi⟩

theorem bankNatural {x : L.Sets} (h : InOmega L.world.mem x) :
    L.world.mem x (L.bank A) := by
  apply (L.world.omegaTest x).mp h
  · intro z hz
    have e := L.ambient.ext z _ (fun t => iff_of_false (hz t) (L.emptyLabel A t))
    rw [e]
    exact (L.bankMem A _).mpr ⟨_,A.start,L.zeroRetained A,rfl⟩
  intro z hz v hv
  obtain ⟨y,hy,k⟩ := (L.bankInductive A).2 z hz
  rwa [L.ambient.ext v y (fun t => (hv t).trans (k t).symm)]

include A in
theorem covers {x : L.Sets} (h : InOmega L.world.mem x) :
    ∃ i, L.Digit A i ∧ L.label i = x := by
  obtain ⟨i,ni,hi,rfl⟩ := (L.bankMem A _).mp (L.bankNatural A h)
  exact ⟨i,⟨ni,hi,h⟩,rfl⟩

theorem digitZero : L.Digit A A.zero := by
  refine ⟨A.start,L.zeroRetained A,(L.world.omegaTest _).mpr ?_⟩
  exact fun _ base _ => base _ (L.emptyLabel A)

theorem digitSucc (h : L.Digit A i) : L.Digit A (A.succ i) := by
  refine ⟨A.next _ h.1,L.succRetained A h.1 h.2.1,(L.world.omegaTest _).mpr ?_⟩
  intro t init step
  exact step _ ((L.world.omegaTest _).mp h.2.2 t init step) _ (L.succLabel A h.1 h.2.1)

theorem distinct (r : D.R i j) : L.outer.read i ≠ L.outer.read j :=
  L.base.distinct (x := D.cls i) (y := D.cls j) r

theorem reflectEq (hi : D.R i A.block) (hj : D.R j A.block)
    (e : L.outer.read i = L.outer.read j) : D.E i j := by
  rcases A.compare _ _ hi hj with h|m|m
  · exact h
  · exact (L.distinct m e).elim
  exact (L.distinct m e.symm).elim

theorem digitEq (hi : L.Digit A i) (hj : L.Digit A j) : L.label i = L.label j ↔ D.E i j := by
  refine ⟨fun e => L.reflectEq A hi.1 hj.1 ?_,L.labelEq⟩
  rw [← L.asLabel hi.2.1,← L.asLabel hj.2.1,e]

theorem digitMem (hi : L.Digit A i) (hj : L.Digit A j) :
    L.world.mem (L.label i) (L.label j) ↔ D.R i j := by
  change L.outer.mem (L.label i).val (L.label j).val ↔ _
  rw [L.asLabel hi.2.1,L.asLabel hj.2.1]
  refine ⟨fun m => ?_,L.outerIn⟩
  rcases A.compare _ _ hi.1 hj.1 with eq|l|r
  · rw [L.outerEq eq] at m
    exact (L.base.noPair (X := L.outer.read j) (Y := L.outer.read j) m m).elim
  · exact l
  exact (L.base.noPair (X := L.outer.read i) (Y := L.outer.read j) m (L.outerIn r)).elim

theorem omegaInduction {P : L.Sets → Prop} (cut : G.Slice L.world.mem P)
    (base : P (L.label A.zero))
    (step : ∀ i, L.Digit A i → P (L.label i) → P (L.label (A.succ i)))
    {x : L.Sets} (hx : InOmega L.world.mem x)
    (natCut : G.Slice L.world.mem (InOmega L.world.mem)) : P x := by
  obtain ⟨o,ho⟩ := natCut (L.bank A)
  obtain ⟨s,hs⟩ := cut o
  have hit (x : L.Sets) : L.world.mem x s ↔ InOmega L.world.mem x ∧ P x := by
    rw [hs]
    change L.world.mem x o ∧ P x ↔ _
    rw [ho]
    change (L.world.mem x (L.bank A) ∧ InOmega L.world.mem x) ∧ P x ↔ _
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨L.bankNatural A h.1,h.1⟩,h.2⟩⟩
  refine ((hit x).mp ((L.world.omegaTest _).mp hx s ?_ ?_)).2
  · intro z hz
    rw [L.ambient.ext z _ (fun t => iff_of_false (hz t) (L.emptyLabel A t))]
    exact (hit _).mpr ⟨(L.digitZero A).2.2,base⟩
  intro y hy z hz
  obtain ⟨ny,py⟩ := (hit y).mp hy
  obtain ⟨i,hi,rfl⟩ := L.covers A ny
  have k := L.succLabel A hi.1 hi.2.1
  rw [L.ambient.ext z _ (fun t => (hz t).trans (k t).symm)]
  exact (hit _).mpr ⟨(L.digitSucc A hi).2.2,step i hi py⟩

#print axioms digitMem
#print axioms omegaInduction
end Kit
end LTF.TOPQUOT

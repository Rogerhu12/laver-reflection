import LTF.TOP1.HeightPrefix

/-! T1-R: a rank is independent of the size and choice of the
arithmetic certificate. The proof minimizes a definable disagreement
in the PA model, including nonstandard name codes. -/
namespace LTF.TOP1.HeightCode
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {seed : M → M → Prop}

theorem stepUnique (a : Recipe D seed) {t u x v w : M}
    (p : Step seed t x v) (q : Step seed u x w)
    (ordT : ∀ z k, mark t z k → OrdCode k)
    (ordU : ∀ z k, mark u z k → OrdCode k)
    (lower : ∀ z k l, lt z x → mark t z k → mark u z l → k = l) :
    v = w := by
  rcases p with sv | ⟨s,rfl,totT,kT⟩
  · rcases q with sw | ⟨s,e,_,_⟩
    · exact a.seedUnique x v w sv sw
    · exact (a.disjoint x v s sv e).elim
  · rcases q with sw | ⟨s',eq,totU,kU⟩
    · exact (a.disjoint (bag s) w s sw rfl).elim
    · obtain rfl := Names.bag_inj eq
      rcases kT with ⟨emptyT,rfl⟩ | ⟨m,hm,vm⟩
      · rcases kU with ⟨_,rfl⟩ | ⟨n,hn,_⟩
        · rfl
        · obtain ⟨z,bz,_⟩ := hn.1
          exact (emptyT z bz).elim
      · rcases kU with ⟨emptyU,_⟩ | ⟨n,hn,wn⟩
        · obtain ⟨z,bz,_⟩ := hm.1
          exact (emptyU z bz).elim
        · obtain ⟨z,bz,mz⟩ := hm.1
          obtain ⟨y,byy,ny⟩ := hn.1
          obtain ⟨i,zi⟩ := totU z bz
          obtain ⟨j,yj⟩ := totT y byy
          have iz : m = i := lower z m i (Names.bit_below_label bz) mz zi
          have jy : j = n := lower y j n (Names.bit_below_label byy) yj ny
          have mn : LeCode m n := iz.symm ▸ hn.2 z i bz zi
          have nm : LeCode n m := jy ▸ hm.2 y j byy yj
          have eq := antisymm (ordU y n ny) mn nm
          rw [eq] at vm
          exact nextUnique vm wn

theorem agree (a : Recipe D seed) {n m t u x v w : M}
    (p : Prefix D seed n t) (q : Prefix D seed m u)
    (ev : mark t x v) (ew : mark u x w) : v = w := by
  let Bad := fun z => ∃ i j, mark t z i ∧ mark u z j ∧ i ≠ j
  have bd : Definable Bad := by
    unfold Bad mark bit pair S
    definable
  apply Classical.byContradiction
  intro neq
  obtain ⟨z,⟨i,j,mi,mj,ne⟩,small⟩ :=
    Names.least bd x ⟨v,w,ev,ew,neq⟩
  apply ne
  apply stepUnique a (p.1 z i mi).2.2.2 (q.1 z j mj).2.2.2
    (fun x v m => (p.1 x v m).2.2.1) (fun x v m => (q.1 x v m).2.2.1)
  intro y i j hy mi mj
  exact Classical.byContradiction fun h => small y hy ⟨i,j,mi,mj,h⟩

theorem valueUnique (a : Recipe D seed) {x v w : M}
    (p : Value D seed x v) (q : Value D seed x w) : v = w := by
  obtain ⟨_,_,pt,pv⟩ := p
  obtain ⟨_,_,qt,qw⟩ := q
  exact agree a pt qt pv qw

theorem valueDomain {x v : M} (p : Value D seed x v) : D x := by
  obtain ⟨_,_,pt,pv⟩ := p
  exact (pt.1 x v pv).2.1

theorem valueSeed (a : Recipe D seed) {x v : M} (dx : D x)
    (h : seed x v) : Value D seed x v := by
  obtain ⟨w,n,t,pt,mw⟩ := valueTotal a dx
  rcases (pt.1 x w mw).2.2.2 with sw | ⟨s,eq,_,_⟩
  · have e := a.seedUnique x w v sw h
    exact ⟨n,t,pt,e ▸ mw⟩
  · exact (a.disjoint x v s h eq).elim

/-- The member ranks of an actual bag are strictly below its value,
and are cofinal below that value. No ordinal label is introduced
by choosing an arbitrary upper bound. -/
theorem valueBag (a : Recipe D seed) {s v : M}
    (p : Value D seed (bag s) v) :
    (∀ z, bit s z → ∃ w, Value D seed z w ∧ mem w v) ∧
    (∀ i, OrdCode i → mem i v →
      ∃ z w, bit s z ∧ Value D seed z w ∧ LeCode i w) := by
  obtain ⟨n,t,pt,mv⟩ := p
  rcases (pt.1 (bag s) v mv).2.2.2 with h | ⟨s',eq,total,k⟩
  · exact (a.disjoint (bag s) v s h rfl).elim
  · obtain rfl := Names.bag_inj eq
    rcases k with ⟨empty,rfl⟩ | ⟨w,mw,nw⟩
    · exact ⟨fun z bz => (empty z bz).elim,
        fun i _ hi => (Names.zeroEmpty i hi).elim⟩
    · constructor
      · intro z bz
        obtain ⟨q,mq⟩ := total z bz
        exact ⟨q,⟨n,t,pt,mq⟩,
          (nextView nw ((pt.1 z q mq).2.2.1)).mpr (mw.2 z q bz mq)⟩
      · intro i oi hi
        obtain ⟨z,bz,mz⟩ := mw.1
        exact ⟨z,w,bz,⟨n,t,pt,mz⟩,(nextView nw oi).mp hi⟩

theorem valueDef (a : Recipe D seed) : Definable₂ (Value D seed) := by
  have md := FiniteGraph.memDef (M := M)
  have dd := a.domainDef
  have ds := a.seedDef
  unfold Value Prefix Step Maximum LeCode OrdCode NextCode Names.ord Names.bag mark bit pair S
  definable

#print axioms agree
#print axioms valueUnique
#print axioms valueBag
#print axioms valueDef
end LTF.TOP1.HeightCode

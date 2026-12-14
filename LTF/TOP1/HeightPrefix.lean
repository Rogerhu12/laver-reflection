import LTF.TOP1.HeightCode

/-! T1-R: one internally finite rank certificate for all names below
an arbitrary arithmetic bound. This is independent of the eventual
choice of infinite rank, history and action tags. Bag rows retain
all their actual members; an atom must have a disjoint seed tag. -/
namespace LTF.TOP1.HeightCode
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
variable {M : Type} [Ops M] {D : M → Prop} {seed : M → M → Prop}

structure Recipe (D : M → Prop) (seed : M → M → Prop) : Prop where
  domainDef : Definable D
  seedDef : Definable₂ seed
  seedOrd : ∀ x v, seed x v → OrdCode v
  seedUnique : ∀ x v w, seed x v → seed x w → v = w
  disjoint : ∀ x v s, seed x v → x ≠ bag s
  cases : ∀ x, D x → (∃ v, seed x v) ∨
    ∃ s, x = bag s ∧ ∀ z, bit s z → D z

def Step (seed : M → M → Prop) (t x v : M) :=
  seed x v ∨ ∃ s, x = bag s ∧
    (∀ z, bit s z → ∃ w, mark t z w) ∧
    (((∀ z, ¬ bit s z) ∧ v = ord (num 0) (num 0)) ∨
      ∃ w, Maximum t s w ∧ NextCode w v)

def Prefix (D : M → Prop) (seed : M → M → Prop) (n t : M) :=
  (∀ x v, mark t x v → lt x n ∧ D x ∧ OrdCode v ∧ Step seed t x v) ∧
  (∀ x, lt x n → D x → ∃ v, mark t x v) ∧
  (∀ x v w, mark t x v → mark t x w → v = w)

private theorem prefixDef (a : Recipe D seed) :
    Definable (fun n => ∃ t, Prefix D seed n t) := by
  have md := FiniteGraph.memDef (M := M)
  have dd := a.domainDef
  have ds := a.seedDef
  unfold Prefix Step Maximum LeCode OrdCode NextCode Names.ord Names.bag mark bit pair S
  definable

variable [IsPA M]

theorem Step.transfer {t u x v : M} (a : Step seed t x v)
    (same : ∀ z w, lt z x → (mark t z w ↔ mark u z w)) :
    Step seed u x v := by
  rcases a with old | ⟨s,rfl,total,empty | ⟨w,maximum,next⟩⟩
  · exact .inl old
  · refine .inr ⟨s,rfl,?_,.inl empty⟩
    intro z bz
    obtain ⟨q,hq⟩ := total z bz
    exact ⟨q,(same z q (Names.bit_below_label bz)).mp hq⟩
  · refine .inr ⟨s,rfl,?_,.inr ⟨w,⟨?_,?_⟩,next⟩⟩
    · intro z bz
      obtain ⟨q,hq⟩ := total z bz
      exact ⟨q,(same z q (Names.bit_below_label bz)).mp hq⟩
    · obtain ⟨z,bz,hz⟩ := maximum.1
      exact ⟨z,bz,(same z w (Names.bit_below_label bz)).mp hz⟩
    · intro z q bz hz
      exact maximum.2 z q bz ((same z q (Names.bit_below_label bz)).mpr hz)

theorem buildStep (a : Recipe D seed) {n t : M} (p : Prefix D seed n t)
    (dn : D n) : ∃ v, OrdCode v ∧ Step seed t n v := by
  rcases a.cases n dn with ⟨v,hv⟩ | ⟨s,rfl,ds⟩
  · exact ⟨v,a.seedOrd n v hv,.inl hv⟩
  · have total (z : M) (bz : bit s z) :=
      p.2.1 z (Names.bit_below_label bz) (ds z bz)
    by_cases ne : ∃ z, bit s z
    · obtain ⟨w,mw⟩ := maximum t s total (fun x v m => (p.1 x v m).2.2.1) p.2.2 ne
      obtain ⟨z,bz,hz⟩ := mw.1
      obtain ⟨v,nv⟩ := nextTotal ((p.1 z w hz).2.2.1)
      have ov : OrdCode v := by
        obtain ⟨i,k,_,e⟩ := nv
        exact ⟨i,S k,e⟩
      exact ⟨v,ov,.inr ⟨s,rfl,total,.inr ⟨w,mw,nv⟩⟩⟩
    · exact ⟨ord (num 0) (num 0),⟨num 0,num 0,rfl⟩,
        .inr ⟨s,rfl,total,.inl ⟨fun z bz => ne ⟨z,bz⟩,rfl⟩⟩⟩

theorem extendPrefix (a : Recipe D seed) {n t : M} (p : Prefix D seed n t) :
    ∃ u, Prefix D seed (S n) u := by
  by_cases dn : D n
  · obtain ⟨v,ov,sv⟩ := buildStep a p dn
    obtain ⟨j,hj⟩ := Diagonal.singleton n v
    obtain ⟨u,hu⟩ := Join.combine t j
    have view (x w : M) : mark u x w ↔ mark t x w ∨ x = n ∧ w = v := by
      rw [hu,hj]
    have same (x w : M) (l : lt x n) : mark t x w ↔ mark u x w := by
      rw [view]
      exact ⟨Or.inl,fun h => h.elim id (fun h => (lt_irrefl n (h.1 ▸ l : lt n n)).elim)⟩
    refine ⟨u,?_,?_,?_⟩
    · intro x w m
      rcases (view x w).mp m with old | ⟨rfl,rfl⟩
      · obtain ⟨l,dx,ow,s⟩ := p.1 x w old
        exact ⟨lt_succ.mpr (.inl l),dx,ow,
          s.transfer (fun z q hz => same z q (lt_trans hz l))⟩
      · exact ⟨lt_succ_self _,dn,ov,sv.transfer same⟩
    · intro x l dx
      rcases lt_succ.mp l with small | rfl
      · obtain ⟨w,m⟩ := p.2.1 x small dx
        exact ⟨w,(view x w).mpr (.inl m)⟩
      · exact ⟨v,(view _ v).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro x w q mw mq
      rcases (view x w).mp mw with old | ⟨ex,ew⟩
      · rcases (view x q).mp mq with old' | ⟨ex,_⟩
        · exact p.2.2 x w q old old'
        · exact (lt_irrefl n (ex ▸ (p.1 x w old).1 : lt n n)).elim
      · rcases (view x q).mp mq with old | ⟨_,eq⟩
        · exact (lt_irrefl n (ex ▸ (p.1 x q old).1 : lt n n)).elim
        · exact ew.trans eq.symm
  · refine ⟨t,?_,?_,p.2.2⟩
    · intro x w m
      obtain ⟨l,dx,ow,s⟩ := p.1 x w m
      exact ⟨lt_succ.mpr (.inl l),dx,ow,s⟩
    · intro x l dx
      rcases lt_succ.mp l with small | rfl
      · exact p.2.1 x small dx
      · exact (dn dx).elim

theorem prefixTotal (a : Recipe D seed) (n : M) :
    ∃ t, Prefix D seed n t := by
  apply induction_on n (prefixDef a)
  · exact ⟨num 0,fun _ _ m => (not_lt_zero _ (Names.bit_lt m)).elim,
      fun x l => (not_lt_zero x l).elim,
      fun _ _ _ m => (not_lt_zero _ (Names.bit_lt m)).elim⟩
  · rintro n ⟨t,p⟩
    exact extendPrefix a p

def Value (D : M → Prop) (seed : M → M → Prop) (x v : M) :=
  ∃ n t, Prefix D seed n t ∧ mark t x v

theorem valueTotal (a : Recipe D seed) {x : M} (dx : D x) :
    ∃ v, Value D seed x v := by
  obtain ⟨t,p⟩ := prefixTotal a (S x)
  obtain ⟨v,m⟩ := p.2.1 x (lt_succ_self _) dx
  exact ⟨v,S x,t,p,m⟩

theorem valueOrd {x v : M} (h : Value D seed x v) : OrdCode v := by
  obtain ⟨n,t,p,m⟩ := h
  exact (p.1 x v m).2.2.1

#print axioms buildStep
#print axioms prefixTotal
#print axioms valueTotal
end LTF.TOP1.HeightCode

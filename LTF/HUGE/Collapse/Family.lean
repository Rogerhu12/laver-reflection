import LTF.HUGE.Collapse.Chain

/-! Propagation of the regular strong limit property through the whole
internal sequence. The induction predicate refers only to the sequence
and to first-order properties of its values. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n w K D o : X}

def Traces (r : X → X → Prop) (K n x : X) :=
  ∀ i, r i n → ∃ j a b, Next r i j ∧ Reads r K i a ∧ Reads r K j b ∧ TraceType r x b a

def Points (r : X → X → Prop) (K n x : X) :=
  ∀ i, r i n → ∀ a, Reads r K i a → r a x

structure Family (r : X → X → Prop) (I U n w K k t D o : X) : Prop where
  A : Chain r n w K k t D o
  S : Seed r I U k t
  tr : Large r U (Traces r K n)

theorem family (Z : ZFC r) (H : HasMeasure r n) :
    ∃ I U w K k t D o, Family r I U n w K k t D o := by
  obtain ⟨hn,ne,w,K,k,t,I,U,om,seq,idx,h,c,f,l,q⟩ := H
  obtain ⟨D,o,s,e,g,j,a,u,v⟩ := seq
  have A : Chain r n w K k t D o :=
    ⟨kit Z n,om,fun i => (om i).trans (Z.natural i).symm,(om n).mpr hn,ne,s,e,g,j,a,u,v⟩
  obtain ⟨b,p,m⟩ := q
  exact ⟨I,U,w,K,k,t,D,o,A,⟨A.Z,idx,h,c,f,l,(A.info j).1,(A.info a).1,A.kt⟩,
    b,p,fun x i => ((m x).mp i).2⟩

namespace Family
variable (F : Family r I U n w K k t D o)
include F

theorem traceAt (p : r i n) (s : Next r i j) (u : Reads r K i a) (v : Reads r K j b) :
    Large r U (fun x => TraceType r x b a) := by
  apply F.tr.mono
  intro x h
  obtain ⟨j',a',b',s',u',v',q⟩ := h i p
  have e := F.A.Z.nextEq s' s
  subst j'
  have ea := F.A.same u' u
  have eb := F.A.same v' v
  subst a' b'
  exact q

theorem drops : Drops r U k := by
  obtain ⟨j,s⟩ := F.A.Z.next o
  obtain ⟨b,v,g⟩ := F.A.card j (F.A.nextIndex F.A.zeroIndex s)
  exact F.S.drops g.1 (F.A.strict F.A.first v (stepMem s))
    (F.traceAt F.A.zeroIndex s F.A.first v)

theorem points : Large r U (Points r K n) := by
  let P := fun i x => ∀ a, Reads r K i a → r a x
  have q : D2 r P := by
    intro Γ sc i x u v
    unfold P
    apply TypedPure.all
    exact .imp (.reads (par K) (.wk u) .top) (.mem .top (.wk v))
  apply F.S.small F.A.nk q
  intro i l
  obtain ⟨a,e,_⟩ := F.A.card i (F.A.extend l)
  exact (F.S.point (F.A.below l e)).mono (fun _ h _ g => F.A.same e g ▸ h)

theorem good : ∀ i, r i D → ∀ a, Reads r K i a → Good r a := by
  let P := fun i => ∀ a, Reads r K i a → Good r a
  have q : D1 r P := by
    intro Γ sc i u
    unfold P
    apply TypedPure.all
    exact .imp (.reads (par K) (.wk u) .top) (goodDef .top)
  apply F.A.Z.inductionOn D q
  intro i h prev a v
  rcases F.A.peel h with e|⟨j,p,s⟩
  · subst i
    exact F.A.same F.A.first v ▸ F.S.good F.drops
  have jn := F.A.prev h p
  have jd := F.A.extend jn
  obtain ⟨b,u,g⟩ := F.A.card j jd
  exact F.S.goodStep (prev j p jd b u) g.1 (F.A.info v).1 (F.A.sub v)
    (F.traceAt jn s u v)

theorem goodTop : Good r t := F.good n F.A.nd t F.A.last

theorem limit (v : Reads r K i a) : Limit r a := by
  have h := F.A.info v
  exact (F.good i (graphKey F.A.graph v) a v).1.limit F.A.Z h.1 h.2.1 ⟨n,F.A.index⟩

end Family
#print axioms family
#print axioms Family.goodTop
end LTF.HUGE.Standard.Collapse

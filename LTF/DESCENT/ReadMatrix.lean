import LTF.DESCENT.ReadTerms

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate LTF.I.Translate.Internal
open LTF.I.Translate.PAInd LTF.I.Translate.Source
namespace Bridge
variable (T : Bridge L A)
variable {a b d p q : M}

theorem eqRule
    (l : T.TermAt a d (S (S d)) (high d) p) (r : T.TermAt b d (S (S d)) (high (S d)) q) :
    T.Matrix (node 6 a b) d (relationAt 0 d p q) := by
  refine ⟨BoundedReading.eqRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨x,hx,fx,s⟩ := l.2 e he (left (le_refl _))
  obtain ⟨y,hy,fy,t⟩ := r.2 e he (right (le_refl _))
  obtain ⟨k,u,hu,⟨n,_,hn⟩,f,r₁,r₂,ix,iy⟩ :=
    T.pick (T.join (T.actual he) (T.join (T.holds he (node 6 a b))
      (T.join fx (T.join fy (T.join (T.above x) (T.above y))))))
  obtain ⟨v,hv,ev⟩ := r₁ n hn
  obtain ⟨w,hw,ew⟩ := r₂ n hn
  have comp := T.compare k u hu x y ix iy hx.1 hy.1 v w hv hw
  exact (claimRelationEq L.world d e p q x y s t g hg).trans
    ((T.arith.equal x y hx hy).trans (comp.1.trans
      ((eqCell ev ew).truth.symm.trans (f n hn).symm)))

theorem memRule
    (l : T.TermAt a d (S (S d)) (high d) p) (r : T.TermAt b d (S (S d)) (high (S d)) q) :
    T.Matrix (node 7 a b) d (relationAt 1 d p q) := by
  refine ⟨BoundedReading.memRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨x,hx,fx,s⟩ := l.2 e he (left (le_refl _))
  obtain ⟨y,hy,fy,t⟩ := r.2 e he (right (le_refl _))
  obtain ⟨k,u,hu,⟨n,_,hn⟩,f,r₁,r₂,ix,iy⟩ :=
    T.pick (T.join (T.actual he) (T.join (T.holds he (node 7 a b))
      (T.join fx (T.join fy (T.join (T.above x) (T.above y))))))
  obtain ⟨v,hv,ev⟩ := r₁ n hn
  obtain ⟨w,hw,ew⟩ := r₂ n hn
  have comp := T.compare k u hu x y ix iy hx.1 hy.1 v w hv hw
  exact (claimRelationMem L.world d e p q x y s t g hg).trans
    ((T.arith.less x y hx hy).trans (comp.2.trans
      ((ltCell ev ew).truth.symm.trans (f n hn).symm)))

theorem impRule (l : T.Matrix a d p) (r : T.Matrix b d q) :
    T.Matrix (node 8 a b) d (bin 3 p q) := by
  refine ⟨BoundedReading.impRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨_,_,_,⟨n,dn,hn⟩,f,fa,fb⟩ :=
    T.pick (T.join (T.actual he) (T.join (T.holds he (node 8 a b))
      (T.join (T.holds he a) (T.holds he b))))
  rw [L.world.readInternalImp,l.2 _ he g hg,r.2 _ he g hg,
    f n hn,fa n hn,fb n hn]
  exact (impCell (l.1 n dn).1 (r.1 n dn).1).truth.symm

theorem bothRule (l : T.Matrix a d p) (r : T.Matrix b d q) :
    T.Matrix (node 9 a b) d (conj p q) := by
  refine ⟨BoundedReading.bothRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨_,_,_,⟨n,dn,hn⟩,f,fa,fb⟩ :=
    T.pick (T.join (T.actual he) (T.join (T.holds he (node 9 a b))
      (T.join (T.holds he a) (T.holds he b))))
  rw [L.world.readInternalBoth,l.2 _ he g hg,r.2 _ he g hg,
    f n hn,fa n hn,fb n hn]
  exact (conjCell (l.1 n dn).1 (r.1 n dn).1).truth.symm

theorem botRule (d : M) :
    T.Matrix (node 10 (num 0) (num 0)) d (botCode M) := by
  refine ⟨BoundedReading.botRule blankLaws d,?_⟩
  intro e he g hg
  obtain ⟨_,_,_,⟨n,_,hn⟩,f⟩ :=
    T.pick (T.join (T.actual he) (T.holds he (node 10 (num 0) (num 0))))
  exact (claimBottom L.world e d g hg).trans ((Source.bot n).truth.symm.trans (f n hn).symm)

#print axioms eqRule
#print axioms impRule
end Bridge
end LTF.DESCENT.Readout

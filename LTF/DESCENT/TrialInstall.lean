import LTF.DESCENT.TrialProject

/-! A universal counterexample can be placed in the fresh *outer*
slot. Earlier requests used the same state and are unaffected. No
syntactic compilation or choice of an external finite syntax tree
enters this construction. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}

theorem equivalent (w : Scene L p d) (a : Fits e d) (b' : Fits f d)
    (same : ∀ i r, Lookup e i r → Lookup f i r) :
    atEnv e w = atEnv f w := by
  refine samePoint (w := atEnv e w) (z := atEnv f w) rfl rfl ?_
  apply (projectGood e w.valid).agree (projectGood f w.valid)
  intro i x g
  obtain ⟨j,r⟩ := existsLookup e i
  exact (fromName g.1 b' (same _ _ r)).mpr ((fromName g.1 a r).mp g)

theorem sameChange (w : Scene L p d) (h : Fits e d) (l : lt y d)
    (a : Change e i y f) (r : Change e i y x) : atEnv f w = atEnv x w := by
  apply equivalent w (h.change l a) (h.change l r)
  intro j k g
  by_cases eq : j = i
  · subst j
    rw [unique g a.1]
    exact r.1
  obtain ⟨z,t⟩ := existsLookup e j
  rw [unique g (a.2 j eq z t)]
  exact r.2 j eq z t

theorem install (low : lt i d) (slot : lt x d) (fit : Fits e x)
    (assign : Change e i x f) (edit : (Env.edit p d).under i (atEnv e w) z) :
    ∃ u, (Env.edit p d).under x w u ∧ atEnv f u = z := by
  have hv : Env.Good P d b (z.col (num 0)) z.arg := z.valid
  obtain ⟨a,r⟩ := hv.get low
  have ok : P.ok (w.col (num 0)) a := by
    have hc : w.col = z.col := edit.2.1
    rw [hc]
    exact hv.ok r
  obtain ⟨v,good,other,atX⟩ := Env.install p w.valid slot ok
  let u : Scene L p d := ⟨w.col,w.time,v,w.bound,w.src,w.front,good⟩
  have old := fit.raise slot
  have new := old.change slot assign
  refine ⟨u,⟨rfl,rfl,other⟩,samePoint (w := atEnv f u) (z := z) edit.2.1 edit.1 ?_⟩
  apply (projectGood f good).agree hv
  intro j y t
  by_cases eq : j = i
  · subst j
    rw [good.unique ((fromName low new assign.1).mp t) atX]
    exact r
  obtain ⟨k,fk⟩ := existsLookup e j
  have atK := (fromName t.1 new (assign.2 j eq k fk)).mp t
  have ne : k ≠ x := by
    intro eq
    have h := fit j k fk
    rw [eq] at h
    exact lt_irrefl _ h
  exact (edit.2.2 _ eq y).mp ((fromName t.1 old fk).mpr ((other _ ne y).mpr atK))

theorem unchanged (fit : Fits e x) (slot : lt x d)
    (edit : (Env.edit p d).under x w z) : atEnv e w = atEnv e z := by
  apply atOff (fit.raise slot) _ edit
  intro j _ y q eq
  have h := fit j y q
  rw [eq] at h
  exact lt_irrefl _ h

#print axioms install
#print axioms unchanged
end LTF.DESCENT.Trial

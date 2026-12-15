import LTF.CHOICE.TapePath

/-! The definable union of the decisions in a Henkin path, including
membership and nonmembership of all internal well-formed codes. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.EXPORT.SchemeLogic
open LTF.LA2.Checker (Subst)
open LTF.RULES.Key (freeKey)
variable {s : M}

def V (s q : M) := ∃ n p, At s n p ∧ Implies p q

theorem theoryDef (s : M) : Definable (V s) := by
  unfold Definable V
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ (atDef s) (dt_var 1) (dt_var 0))
    (app₂ impliesDefinable (dt_var 0) (dt_var 2))

theorem seed (h : Consistent s) : V s s :=
  ⟨_,_,initial s,Implies.refl (formed h.1)⟩

theorem V.form (h : V s p) : Formed p := by
  obtain ⟨_,_,_,d⟩ := h
  exact d.2.1

theorem V.byImplies (h : V s p) (d : Implies p q) : V s q := by
  obtain ⟨n,a,h,g⟩ := h
  exact ⟨n,a,h,g.trans d⟩

theorem V.joint (h : V s p) (k : V s q) (hs : Consistent s) :
    ∃ a, Consistent a ∧ (∃ n, At s n a) ∧ Implies a p ∧ Implies a q := by
  obtain ⟨n,a,l,f⟩ := h
  obtain ⟨m,b,r,g⟩ := k
  obtain ⟨c,t,w⟩ := stage hs (add n m)
  exact ⟨c,w,⟨_,t⟩,(l.mono hs t (le_add_right ..)).trans f,
    (r.mono hs t (le_add_left ..)).trans g⟩

theorem proof (hs : Consistent s) (w : Formed p) (d : Built p) : V s p :=
  (seed hs).byImplies ⟨formed hs.1,w,builtMP (builtK w (formed hs.1)) d⟩

theorem V.mp (d : V s (arrow p q)) (h : V s p) (hs : Consistent s) (w : Formed q) :
    V s q := by
  obtain ⟨a,ha,⟨n,t⟩,f,g⟩ := d.joint h hs
  have u : Local [a] (arrow p q) :=
    (Local.leaf (f.1.arrow f.2.1) f.2.2).app (.hyp f.1) f.2.1
  have v : Local [a] p := (Local.leaf (g.1.arrow g.2.1) g.2.2).app (.hyp g.1) g.2.1
  exact ⟨n,a,t,f.1,w,(Local.discharge f.1 (u.app v w)).closed⟩

theorem V.exclude (pos : V s p) (neg : V s (notCode p)) (hs : Consistent s) : False := by
  obtain ⟨a,h,_,l,r⟩ := pos.joint neg hs
  exact noContradiction h l r

theorem V.decided (hs : Consistent s) (w : WF p) :
    V s p ∨ (V s (notCode p) ∧ ∀ x a, p = universal x a →
      ∃ z b, lt p (freeKey z) ∧ Subst x (freeKey z) a b ∧ V s (notCode b)) := by
  obtain ⟨q,t,_⟩ := stage hs (S p)
  obtain ⟨_,_,k⟩ := t.previous
  rcases k.1.2.2 w with l | ⟨r,g⟩
  · exact .inl ⟨_,_,t,l⟩
  refine .inr ⟨⟨_,_,t,r⟩,?_⟩
  intro i a e
  obtain ⟨z,b,h,sub,neg⟩ := g i a e
  exact ⟨z,b,h,sub,_,_,t,neg⟩

theorem V.neg (hs : Consistent s) (w : WF p) : V s (notCode p) ↔ ¬ V s p :=
  ⟨fun n h => h.exclude n hs,fun h => ((decided hs w).resolve_left h).1⟩

theorem V.imp (hs : Consistent s) (w : WF p) (v : WF q) :
    V s (arrow p q) ↔ (V s p → V s q) := by
  refine ⟨fun d h => d.mp h hs (formed v),?_⟩
  intro k
  by_cases h : V s p
  · exact (k h).byImplies ⟨formed v,(formed w).arrow (formed v),builtK (formed v) (formed w)⟩
  have step : Local [p,notCode p] q :=
    Local.explode (formed w) (formed v) (.weak _ (.hyp (formed w).not)) (.hyp (formed w))
  exact ((neg hs w).mpr h).byImplies ⟨(formed w).not,(formed w).arrow (formed v),
    (Local.discharge (formed w).not (Local.discharge (formed w) step)).closed⟩

theorem V.instantiate (pos : V s (universal x p)) (w : WF p) (v : WF q)
    (d : Replaced p x y q) : V s q :=
  pos.byImplies ⟨pos.form,formed v,builtInst (formed w) (formed v) d⟩

theorem V.counterexample (hs : Consistent s) (w : WF p) (miss : ¬ V s (universal x p)) :
    ∃ z q, lt (universal x p) (freeKey z) ∧ Subst x (freeKey z) p q ∧ ¬ V s q := by
  obtain ⟨z,q,l,u,n⟩ := ((decided hs (wfAllIntro x w)).resolve_left miss).2 x p rfl
  exact ⟨z,q,l,u,fun pos => pos.exclude n hs⟩

#print axioms theoryDef
#print axioms V.counterexample
#print axioms V.imp
end LTF.CHOICE.Henkin

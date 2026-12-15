import LTF.EXPORT.TranslationLogic

/-! Contextual replacement uses actual independent proofs. Keeping both
directions is necessary in the antecedent of an arithmetic implication. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M] {C D a b c d : M}

def Under (C a b : M) :=
  Formed C ∧ Formed a ∧ Formed b ∧ Built (arrow C (arrow a b))

def Both (C a b : M) := Under C a b ∧ Under C b a

namespace Under

theorem toLocal (h : Under C a b) : Local [C] (arrow a b) :=
  (Local.leaf (h.1.arrow (h.2.1.arrow h.2.2.1)) h.2.2.2).app (Local.hyp h.1)
    (h.2.1.arrow h.2.2.1)

theorem ofLocal (wC : Formed C) (wa : Formed a) (wb : Formed b)
    (h : Local [a,C] b) : Under C a b :=
  ⟨wC,wa,wb,(Local.discharge wC (Local.discharge wa h)).closed⟩

theorem ofImplies (wC : Formed C) (h : Implies a b) : Under C a b := by
  have p : Local [a,C] b :=
    (Local.leaf (h.1.arrow h.2.1) h.2.2).app (Local.hyp h.1) h.2.1
  exact ofLocal wC h.1 h.2.1 p

theorem refl (wC : Formed C) (wa : Formed a) : Under C a a :=
  ofImplies wC (Implies.refl wa)

theorem trans (ab : Under C a b) (bc : Under C b c) : Under C a c := by
  have p : Local [a,C] b := (Local.weak _ ab.toLocal).app (Local.hyp ab.2.1) ab.2.2.1
  have q : Local [a,C] c := (Local.weak _ bc.toLocal).app p bc.2.2.1
  exact ofLocal ab.1 ab.2.1 bc.2.2.1 q

theorem toConj (ab : Under C a b) : Implies (andCode C a) b := by
  have w := ab.1.conj ab.2.1
  have h : Local [andCode C a] (andCode C a) := Local.hyp w
  have hc : Local [andCode C a] C := Local.first ab.1 ab.2.1 h
  have ha : Local [andCode C a] a := Local.second ab.1 ab.2.1 h
  have rule : Local [andCode C a] (arrow C (arrow a b)) :=
    Local.leaf (ab.1.arrow (ab.2.1.arrow ab.2.2.1)) ab.2.2.2
  have out : Local [andCode C a] b :=
    (rule.app hc (ab.2.1.arrow ab.2.2.1)).app ha ab.2.2.1
  exact ⟨w,ab.2.2.1,(Local.discharge w out).closed⟩

theorem ofConj (wC : Formed C) (wa : Formed a)
    (h : Implies (andCode C a) b) : Under C a b := by
  have hc : Local [a,C] C := Local.weak _ (Local.hyp wC)
  have ha : Local [a,C] a := Local.hyp wa
  have hb : Local [a,C] b :=
    (Local.leaf (h.1.arrow h.2.1) h.2.2).app (hc.combine ha) h.2.1
  exact ofLocal wC wa h.2.1 hb

theorem turn (ab : Under C a b) : Under C (notCode b) (notCode a) := by
  have h : Local [C] (arrow (notCode b) (notCode a)) :=
    Local.turn ab.2.1 ab.2.2.1 ab.toLocal
  exact ⟨ab.1,ab.2.2.1.not,ab.2.1.not,(Local.discharge ab.1 h).closed⟩

theorem imp (ca : Under C c a) (bd : Under C b d) :
    Under C (arrow a b) (arrow c d) := by
  have wab := ca.2.2.1.arrow bd.2.1
  have hca : Local [c,arrow a b,C] a :=
    (Local.weak _ (Local.weak _ ca.toLocal)).app (Local.hyp ca.2.1) ca.2.2.1
  have hab : Local [c,arrow a b,C] (arrow a b) := Local.weak _ (Local.hyp wab)
  have hb : Local [c,arrow a b,C] b := hab.app hca bd.2.1
  have hd : Local [c,arrow a b,C] d :=
    (Local.weak _ (Local.weak _ bd.toLocal)).app hb bd.2.2.1
  exact ofLocal ca.1 wab (ca.2.1.arrow bd.2.2.1)
    (Local.discharge ca.2.1 hd)

theorem conj (ac : Under C a c) (bd : Under C b d) :
    Under C (andCode a b) (andCode c d) :=
  (ac.imp bd.turn).turn

theorem all (x : M) (ab : Under C a b) (self : Self a) (fresh : Absent C x) :
    Under C (universal x a) (universal x b) := by
  have spec : Under C (universal x a) a :=
    ofImplies ab.1 (Implies.instantiate ab.2.1 ab.2.1 (self x))
  have step : Implies (andCode C (universal x a)) b := (spec.trans ab).toConj
  have gen : Implies (andCode C (universal x a)) (universal x b) :=
    generalizeRight x step (fresh.conj (Absent.bound x a))
  exact ofConj ab.1 (Formed.all x ab.2.1) gen

theorem «exists» (x : M) (ab : Under C a b) (self : Self b) (fresh : Absent C x) :
    Under C (notCode (universal x (notCode a)))
      (notCode (universal x (notCode b))) :=
  (ab.turn.all x self.not fresh).turn

theorem frame (dc : Implies D C) (ab : Under C a b) : Under D a b := by
  have hc : Local [a,D] C :=
    (Local.leaf (dc.1.arrow dc.2.1) dc.2.2).app (Local.weak _ (Local.hyp dc.1)) dc.2.1
  have rule : Local [a,D] (arrow C (arrow a b)) :=
    Local.leaf (ab.1.arrow (ab.2.1.arrow ab.2.2.1)) ab.2.2.2
  have hb : Local [a,D] b :=
    (rule.app hc (ab.2.1.arrow ab.2.2.1)).app (Local.hyp ab.2.1) ab.2.2.1
  exact ofLocal dc.1 ab.2.1 ab.2.2.1 hb

end Under

namespace Both

theorem refl (wC : Formed C) (wa : Formed a) : Both C a a :=
  ⟨Under.refl wC wa,Under.refl wC wa⟩

theorem symm (p : Both C a b) : Both C b a := ⟨p.2,p.1⟩

theorem trans (ab : Both C a b) (bc : Both C b c) : Both C a c :=
  ⟨ab.1.trans bc.1,bc.2.trans ab.2⟩

theorem neg (ab : Both C a b) : Both C (notCode a) (notCode b) :=
  ⟨ab.2.turn,ab.1.turn⟩

theorem imp (ab : Both C a b) (cd : Both C c d) :
    Both C (arrow a c) (arrow b d) :=
  ⟨ab.2.imp cd.1,ab.1.imp cd.2⟩

theorem conj (ab : Both C a b) (cd : Both C c d) :
    Both C (andCode a c) (andCode b d) :=
  ⟨ab.1.conj cd.1,ab.2.conj cd.2⟩

theorem all (x : M) (ab : Both C a b) (sa : Self a) (sb : Self b)
    (fresh : Absent C x) : Both C (universal x a) (universal x b) :=
  ⟨ab.1.all x sa fresh,ab.2.all x sb fresh⟩

theorem «exists» (x : M) (ab : Both C a b) (sa : Self a) (sb : Self b)
    (fresh : Absent C x) :
    Both C (notCode (universal x (notCode a)))
      (notCode (universal x (notCode b))) :=
  ⟨ab.1.«exists» x sb fresh,ab.2.«exists» x sa fresh⟩

theorem frame (dc : Implies D C) (ab : Both C a b) : Both D a b :=
  ⟨ab.1.frame dc,ab.2.frame dc⟩

end Both

#print axioms Under.all
#print axioms Both.imp
end LTF.EXPORT.Translation

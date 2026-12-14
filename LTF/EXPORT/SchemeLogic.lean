import LTF.EXPORT.LogicalRules
import LTF.EXPORT.LogicalDefined
import LTF.A.DefTerm

/-! Propositional deductions and quantifier congruence over arbitrary
internal formula codes, compiled to the independent checker. -/
namespace LTF.EXPORT.SchemeLogic
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical

variable {M : Type} [Ops M] [IsPA M] {a b c d : M}

def Implies (a b : M) := Formed a ∧ Formed b ∧ Built (arrow a b)

theorem impliesDefinable : Definable₂ (Implies (M := M)) := by
  change DP (fun e : Fin 2 → M =>
    Formed (e 0) ∧ Formed (e 1) ∧ Built (arrow (e 0) (e 1)))
  exact dp_and
    (app₁ formedDefinable (dt_var 0))
    (dp_and (app₁ formedDefinable (dt_var 1))
      (app₁ builtDefinable
        (dt_pair (dt_const (num 3))
          (dt_pair (dt_var 0) (dt_pair (dt_var 1) (dt_const (num 0)))))))

/-- The MP constructor records the formation of its conclusion. No
inversion principle for arbitrary formation certificates is assumed. -/
inductive Local : List M → M → Prop where
  | leaf {Γ a} (w : Formed a) (d : Built a) : Local Γ a
  | hyp {Γ a} (w : Formed a) : Local (a :: Γ) a
  | weak {Γ a} (b : M) : Local Γ a → Local (b :: Γ) a
  | mp {Γ a b} (w : Formed b) :
      Local Γ (arrow a b) → Local Γ a → Local Γ b

namespace Local
variable {Γ Δ : List M}

theorem form (p : Local Γ a) : Formed a := by
  induction p with
  | leaf h _ => exact h
  | hyp h => exact h
  | weak _ _ ih => exact ih
  | mp h _ _ _ _ => exact h

theorem app (f : Local Γ (arrow a b)) (p : Local Γ a) (w : Formed b) :
    Local Γ b := .mp w f p

theorem k (ha : Formed a) (hb : Formed b) : Local Γ (arrow a (arrow b a)) :=
  .leaf (ha.arrow (hb.arrow ha)) (builtK ha hb)

theorem s (ha : Formed a) (hb : Formed b) (hc : Formed c) :
    Local Γ (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))) :=
  .leaf ((ha.arrow (hb.arrow hc)).arrow ((ha.arrow hb).arrow (ha.arrow hc)))
    (builtS ha hb hc)

theorem contra (ha : Formed a) (hb : Formed b) :
    Local Γ (arrow (arrow (notCode b) (notCode a)) (arrow a b)) :=
  .leaf ((hb.not.arrow ha.not).arrow (ha.arrow hb)) (builtC ha hb)

theorem ident (ha : Formed a) : Local Γ (arrow a a) := by
  have p : Local Γ (arrow (arrow a (arrow a a)) (arrow a a)) :=
    (s ha (ha.arrow ha) ha).app (k ha (ha.arrow ha))
    ((ha.arrow (ha.arrow ha)).arrow (ha.arrow ha))
  exact p.app (k ha ha) (ha.arrow ha)

private theorem dischargeAux (p : Local Γ b) :
    ∀ {Δ : List M} {a : M}, Γ = a :: Δ → Formed a → Local Δ (arrow a b) := by
  induction p with
  | leaf w p =>
    intro Δ a _ ha
    exact (k w ha).app (Local.leaf w p) (ha.arrow w)
  | hyp w =>
    intro Δ a eq ha
    cases eq
    exact ident w
  | weak _ p _ =>
    intro Δ a eq ha
    cases eq
    exact (k p.form ha).app p (ha.arrow p.form)
  | mp w f p ih jh =>
    intro Δ a eq ha
    have step := (s ha p.form w).app (ih eq ha)
      ((ha.arrow p.form).arrow (ha.arrow w))
    exact step.app (jh eq ha) (ha.arrow w)

theorem discharge (ha : Formed a) (p : Local (a :: Γ) b) :
    Local Γ (arrow a b) := dischargeAux p rfl ha

private theorem eliminate (p : Local Γ b) : Γ = [] → Built b := by
  induction p with
  | leaf _ h => exact fun _ => h
  | hyp _ => intro eq; cases eq
  | weak _ _ _ => intro eq; cases eq
  | mp _ _ _ ih jh => exact fun eq => builtMP (ih eq) (jh eq)

theorem closed (p : Local [] b) : Built b := eliminate p rfl

theorem explode (ha : Formed a) (hb : Formed b)
    (n : Local Γ (notCode a)) (p : Local Γ a) : Local Γ b := by
  have premise := (k ha.not hb.not).app n (hb.not.arrow ha.not)
  exact ((contra ha hb).app premise (ha.arrow hb)).app p hb

theorem dne (ha : Formed a) : Local Γ (arrow (notCode (notCode a)) a) := by
  have hn := ha.not
  have hd := hn.not
  have n : Local (notCode a :: notCode (notCode a) :: Γ) (notCode (notCode a)) :=
    .weak _ (.hyp hd)
  have absurd : Local (notCode a :: notCode (notCode a) :: Γ)
      (notCode (notCode (notCode a))) := explode hn hd.not n (.hyp hn)
  have premise := discharge hn absurd
  have last := (contra hd ha).app premise (hd.arrow ha)
  exact discharge hd (last.app (.hyp hd) ha)

theorem dni (ha : Formed a) : Local Γ (arrow a (notCode (notCode a))) :=
  (contra ha ha.not.not).app (dne ha.not) (ha.arrow ha.not.not)

theorem turn (ha : Formed a) (hb : Formed b) (f : Local Γ (arrow a b)) :
    Local Γ (arrow (notCode b) (notCode a)) := by
  have x : Local (notCode (notCode a) :: Γ) a :=
    (dne ha).app (.hyp ha.not.not) ha
  have y : Local (notCode (notCode a) :: Γ) b := (Local.weak _ f).app x hb
  have z := (dni hb).app y hb.not.not
  exact (contra hb.not ha.not).app (discharge ha.not.not z) (hb.not.arrow ha.not)

end Local

namespace Implies

theorem refl (ha : Formed a) : Implies a a :=
  ⟨ha,ha,(Local.ident ha).closed⟩

theorem trans (ab : Implies a b) (bc : Implies b c) : Implies a c := by
  obtain ⟨wa,wb,f⟩ := ab
  obtain ⟨_,wc,g⟩ := bc
  have h : Local [a] c := (Local.leaf (wb.arrow wc) g).app
    ((Local.leaf (wa.arrow wb) f).app (.hyp wa) wb) wc
  exact ⟨wa,wc,(Local.discharge wa h).closed⟩

theorem neg (ab : Implies a b) : Implies (notCode b) (notCode a) := by
  obtain ⟨wa,wb,f⟩ := ab
  exact ⟨wb.not,wa.not,(Local.turn wa wb (Local.leaf (wa.arrow wb) f)).closed⟩

theorem imp (ca : Implies c a) (bd : Implies b d) :
    Implies (arrow a b) (arrow c d) := by
  obtain ⟨wc,wa,f⟩ := ca
  obtain ⟨wb,wd,g⟩ := bd
  have wab := wa.arrow wb
  have hca : Local [c,arrow a b] a :=
    (Local.leaf (wc.arrow wa) f).app (.hyp wc) wa
  have hab : Local [c,arrow a b] (arrow a b) := .weak _ (.hyp wab)
  have h : Local [c,arrow a b] d :=
    (Local.leaf (wb.arrow wd) g).app (hab.app hca wb) wd
  exact ⟨wab,wc.arrow wd,(Local.discharge wab (Local.discharge wc h)).closed⟩

theorem dne (ha : Formed a) : Implies (notCode (notCode a)) a :=
  ⟨ha.not.not,ha,(Local.dne ha).closed⟩

theorem dni (ha : Formed a) : Implies a (notCode (notCode a)) :=
  ⟨ha,ha.not.not,(Local.dni ha).closed⟩

theorem conj (ac : Implies a c) (bd : Implies b d) :
    Implies (andCode a b) (andCode c d) := (ac.imp bd.neg).neg

theorem all (x : M) (ab : Implies a b) (self : Self a) :
    Implies (universal x a) (universal x b) := by
  have spec : Implies (universal x a) a :=
    ⟨Formed.all x ab.1,ab.1,builtSelfInst x ab.1 self⟩
  have use := spec.trans ab
  have general := builtGen x use.2.2
  have distribute := builtDist x use.1 ab.2.1 (Absent.bound x a)
  exact ⟨Formed.all x ab.1,Formed.all x ab.2.1,builtMP distribute general⟩

/-- The target has the compact B encoding. The independent source
retains both negations inside its existential binder. -/
theorem pack (x : M) (ua : Implies a b) (rs : Implies c d)
    (self : Self (arrow b (notCode d))) :
    Implies (exAnd x a c) (notCode (universal x (arrow b (notCode d)))) := by
  have forward := (ua.imp rs.neg).trans (dni (ua.1.arrow rs.1.not))
  exact (all x forward self).neg

end Implies

#check Implies.pack
#print axioms Implies.pack
#print axioms impliesDefinable

end LTF.EXPORT.SchemeLogic

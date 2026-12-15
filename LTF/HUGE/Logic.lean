import LTF.HUGE.Formation

/-! Hilbert deductions parameterized by the target row checker. Every
leaf produces a theorem tape for that checker. In particular the reverse
direction cannot call a proof generator with E as a built-in axiom. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (close)
variable {M : Type} [Ops M] [IsPA M] {I : SchemeData M}
  {a b c d : M}

theorem logical (w : Typed I a) (h : Logical (refs (Prov (row I))) a) : TheoremAt I a :=
  close (finite I) (.inr (.inl ⟨a,rfl,typedAt w,.inl h⟩))

theorem builtK (p : Typed I a) (q : Typed I b) :
    TheoremAt I (impS a (impS b a)) :=
  logical (p.imp (q.imp p)) (.inl ⟨a,b,rfl⟩)

theorem builtS (p : Typed I a) (q : Typed I b) (r : Typed I c) :
    TheoremAt I (impS (impS a (impS b c)) (impS (impS a b) (impS a c))) :=
  logical ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))) (.inr (.inl ⟨a,b,c,rfl⟩))

theorem builtC (p : Typed I a) (q : Typed I b) :
    TheoremAt I (impS (impS (negS b) (negS a)) (impS a b)) :=
  logical ((q.neg.imp p.neg).imp (p.imp q)) (.inr (.inr (.inl ⟨a,b,rfl⟩)))

inductive Local (I : SchemeData M) : List M → M → Prop where
  | leaf {Γ a} (w : Typed I a) (d : TheoremAt I a) : Local I Γ a
  | hyp {Γ a} (w : Typed I a) : Local I (a :: Γ) a
  | weak {Γ a} (b : M) : Local I Γ a → Local I (b :: Γ) a
  | mp {Γ a b} (w : Typed I b) :
      Local I Γ (impS a b) → Local I Γ a → Local I Γ b

namespace Local
variable {Γ Δ : List M}

omit [IsPA M] in
theorem form (p : Local I Γ a) : Typed I a := by
  induction p with
  | leaf h _ => exact h
  | hyp h => exact h
  | weak _ _ ih => exact ih
  | mp h _ _ _ _ => exact h

omit [IsPA M] in
theorem app (f : Local I Γ (impS a b)) (p : Local I Γ a) (w : Typed I b) :
    Local I Γ b := .mp w f p

theorem k (ha : Typed I a) (hb : Typed I b) : Local I Γ (impS a (impS b a)) :=
  .leaf (ha.imp (hb.imp ha)) (builtK ha hb)

theorem s (ha : Typed I a) (hb : Typed I b) (hc : Typed I c) :
    Local I Γ (impS (impS a (impS b c)) (impS (impS a b) (impS a c))) :=
  .leaf ((ha.imp (hb.imp hc)).imp ((ha.imp hb).imp (ha.imp hc)))
    (builtS ha hb hc)

theorem contra (ha : Typed I a) (hb : Typed I b) :
    Local I Γ (impS (impS (negS b) (negS a)) (impS a b)) :=
  .leaf ((hb.neg.imp ha.neg).imp (ha.imp hb)) (builtC ha hb)

theorem ident (ha : Typed I a) : Local I Γ (impS a a) := by
  have p : Local I Γ (impS (impS a (impS a a)) (impS a a)) :=
    (s ha (ha.imp ha) ha).app (k ha (ha.imp ha))
    ((ha.imp (ha.imp ha)).imp (ha.imp ha))
  exact p.app (k ha ha) (ha.imp ha)

private theorem dischargeAux (p : Local I Γ b) :
    ∀ {Δ : List M} {a : M}, Γ = a :: Δ → Typed I a → Local I Δ (impS a b) := by
  induction p with
  | leaf w p =>
    intro Δ a _ ha
    exact (k w ha).app (Local.leaf w p) (ha.imp w)
  | hyp w =>
    intro Δ a eq ha
    cases eq
    exact ident w
  | weak _ p _ =>
    intro Δ a eq ha
    cases eq
    exact (k p.form ha).app p (ha.imp p.form)
  | mp w f p ih jh =>
    intro Δ a eq ha
    have step := (s ha p.form w).app (ih eq ha)
      ((ha.imp p.form).imp (ha.imp w))
    exact step.app (jh eq ha) (ha.imp w)

theorem discharge (ha : Typed I a) (p : Local I (a :: Γ) b) :
    Local I Γ (impS a b) := dischargeAux p rfl ha

private theorem eliminate (p : Local I Γ b) : Γ = [] → TheoremAt I b := by
  induction p with
  | leaf _ h => exact fun _ => h
  | hyp _ => intro eq; cases eq
  | weak _ _ _ => intro eq; cases eq
  | mp h _ _ ih jh => exact fun eq => Rows.mp (typedAt h) (jh eq) (ih eq)

theorem closed (p : Local I [] b) : TheoremAt I b := eliminate p rfl

theorem explode (ha : Typed I a) (hb : Typed I b)
    (n : Local I Γ (negS a)) (p : Local I Γ a) : Local I Γ b := by
  have premise := (k ha.neg hb.neg).app n (hb.neg.imp ha.neg)
  exact ((contra ha hb).app premise (ha.imp hb)).app p hb

theorem dne (ha : Typed I a) : Local I Γ (impS (negS (negS a)) a) := by
  have hn := ha.neg
  have hd := hn.neg
  have n : Local I (negS a :: negS (negS a) :: Γ) (negS (negS a)) :=
    .weak _ (.hyp hd)
  have absurd : Local I (negS a :: negS (negS a) :: Γ)
      (negS (negS (negS a))) := explode hn hd.neg n (.hyp hn)
  have premise := discharge hn absurd
  have last := (contra hd ha).app premise (hd.imp ha)
  exact discharge hd (last.app (.hyp hd) ha)

theorem dni (ha : Typed I a) : Local I Γ (impS a (negS (negS a))) :=
  (contra ha ha.neg.neg).app (dne ha.neg) (ha.imp ha.neg.neg)

theorem turn (ha : Typed I a) (hb : Typed I b) (f : Local I Γ (impS a b)) :
    Local I Γ (impS (negS b) (negS a)) := by
  have x : Local I (negS (negS a) :: Γ) a :=
    (dne ha).app (.hyp ha.neg.neg) ha
  have y : Local I (negS (negS a) :: Γ) b := (Local.weak _ f).app x hb
  have z := (dni hb).app y hb.neg.neg
  exact (contra hb.neg ha.neg).app (discharge ha.neg.neg z) (hb.neg.imp ha.neg)

end Local

#print axioms Local.turn
end LTF.HUGE.Rows

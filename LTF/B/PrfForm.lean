import LTF.B.Rules
import LTF.B.NumRule
import LTF.B.OutputLift

/-!
# Projecting Horn certificates to a binary proof predicate

The tape and conclusion are the two public arguments. The place multiplier
and number of lines remain private existential witnesses, recovered from
a Horn derivation. Soundness alone does not imply that every tape accepted
by the full checker has such a derivation. The final section isolates an
optional second arithmetic formula, with its exact hypothesis made explicit.
-/
namespace LTF.B.Internal
open Laver.Arith
variable {n m : Nat} {Γ : Context n}

private def acceptsLen (cs : List Clause) (d w q : Term n) : Form n :=
  .ex (Horn.prov cs (nodeT 0 [d.lift, w.lift, .var 0, q.lift]))

/-- ∃ w ∃ l, prov(cs, node(0,[d,w,l,q])). -/
def accepts (cs : List Clause) (d q : Term n) : Form n :=
  .ex (acceptsLen cs d.lift (.var 0) q.lift)

private theorem sub_acceptsLen (cs : List Clause) (s : Sub n m) (d w q : Term n) :
    (acceptsLen cs d w q).sub s = acceptsLen cs (d.sub s) (w.sub s) (q.sub s) := by
  simp only [acceptsLen, Form.ex, Form.sub, Horn.sub_prov, sub_nodeT,
    List.map_cons, List.map_nil, up_term]
  rfl

theorem sub_accepts (cs : List Clause) (s : Sub n m) (d q : Term n) :
    (accepts cs d q).sub s = accepts cs (d.sub s) (q.sub s) := by
  simp only [accepts, Form.ex, Form.sub, sub_acceptsLen, up_term]
  rfl

/-- The relation checks only the two output coordinates. -/
def cert (cs : List Clause) : OutRel where
  atO _ d q := accepts cs d q
  subst s _ d q := sub_accepts cs s d q

theorem accepts_intro {cs : List Clause} {Γ : Context n} (p : RecT n) (a : Term n)
    (h : Proof Γ (Horn.prov cs (verified p a))) : Proof Γ (accepts cs p.tape a) := by
  refine Proof.exI p.span ?_
  rw [Form.inst, sub_acceptsLen, plug_term, plug_term]
  change Proof Γ (acceptsLen cs p.tape p.span a)
  refine Proof.exI p.len ?_
  rw [Form.inst, Horn.sub_prov, sub_nodeT]
  simp only [List.map_cons, List.map_nil, plug_term]
  exact h

theorem accepts_eval (cs : List Clause) (ρ : Env n) (d q : Term n) :
    (accepts cs d q).eval ρ ↔
      ∃ w l : Nat, Horn.Derivation cs (fields (d.eval ρ) w l (q.eval ρ)) := by
  simp only [accepts, acceptsLen, Form.eval_ex, Horn.prov_iff_derivation, eval_nodeT,
    List.map_cons, List.map_nil, Term.eval_lift]
  rfl

theorem accepts_sound {t : Theory} {cs : List Clause}
    (h : ∀ c ∈ cs, Horn.Sound (auth t) c) (ρ : Env n) (d q : Term n) :
    (accepts cs d q).eval ρ → Prf t (d.eval ρ) (q.eval ρ) = true := by
  intro ha
  obtain ⟨w,l,hp⟩ := (accepts_eval cs ρ d q).mp ha
  have auth_all : ∀ {x}, Horn.Derivation cs x → auth t x := by
    intro x hx
    induction hx with
    | zero => exact auth_zero t
    | applyRule hc σ _ _ hl hr => exact h _ hc σ hl hr
  exact (recordOk_fields_iff.mp ((auth_fields t _ _ _ _).mp (auth_all hp))).1

/-- Only the authentic metadata can witness acceptance. -/
theorem accepts_exact {t : Theory} {cs : List Clause}
    (h : ∀ c ∈ cs, Horn.Sound (auth t) c) (ρ : Env n) (d q : Term n) :
    (accepts cs d q).eval ρ ↔
      Horn.Derivation cs (fields (d.eval ρ) (widthCode (d.eval ρ))
        (lenCode (d.eval ρ)) (q.eval ρ)) := by
  rw [accepts_eval]
  constructor
  · rintro ⟨w,l,hp⟩
    have hs := Horn.prov_sound (auth_zero t) h empty (.num (fields (d.eval ρ) w l (q.eval ρ)))
      ((Horn.prov_iff_derivation ..).mpr hp)
    obtain ⟨_,hw,hl⟩ := recordOk_fields_iff.mp ((auth_fields t _ _ _ _).mp hs)
    rw [← hw, ← hl]
    exact hp
  · exact fun h' => ⟨_,_,h'⟩

/-! ## Optional full-checker extension

Slot 0 is the proof, slot 1 the conclusion. Disjunction uses ¬A → B.
The proof of acceptance from the Horn branch does not inspect the other
formula. The semantic equivalence below requires the latter's specification.
-/
def backend (cs : List Clause) (slow : Form 2) : Form 2 :=
  .imp (.neg slow) (accepts cs (.var 0) (.var 1))

def prfArgs (d q : Term n) : Sub 2 n :=
  extend d (extend q Fin.elim0)

theorem backend_sub (cs : List Clause) (slow : Form 2) (d q : Term n) :
    (backend cs slow).sub (prfArgs d q) =
      .imp (.neg (slow.sub (prfArgs d q))) (accepts cs d q) := by
  rw [backend, Form.sub, Form.sub, sub_accepts]
  rfl

theorem backend_intro {cs : List Clause} (slow : Form 2) (d q : Term n)
    (h : Proof Γ (accepts cs d q)) :
    Proof Γ ((backend cs slow).sub (prfArgs d q)) := by
  rw [backend_sub]
  exact .intro (h.more _)

theorem backend_other {cs : List Clause} (slow : Form 2) (d q : Term n)
    (h : Proof Γ (slow.sub (prfArgs d q))) :
    Proof Γ ((backend cs slow).sub (prfArgs d q)) := by
  rw [backend_sub]
  exact Output.left h

theorem backend_eval {t : Theory} {cs : List Clause} {slow : Form 2}
    (h : ∀ c ∈ cs, Horn.Sound (auth t) c)
    (hs : ∀ ρ : Env 2, slow.eval ρ ↔ Prf t (ρ 0) (ρ 1) = true) (ρ : Env 2) :
    (backend cs slow).eval ρ ↔ Prf t (ρ 0) (ρ 1) = true := by
  rw [backend, Form.eval, Form.eval]
  constructor
  · intro g
    by_cases e : slow.eval ρ
    · exact (hs ρ).mp e
    · exact accepts_sound h ρ (.var 0) (.var 1) (g e)
  · exact fun hp hn => False.elim (hn ((hs ρ).mpr hp))

def certBackend (cs : List Clause) (slow : Form 2) : OutRel where
  atO _ d q := (backend cs slow).sub (prfArgs d q)
  subst s _ d q := by
    rw [seqForm]
    apply congrArg (Form.sub · (backend cs slow))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
      rfl

theorem backend_certified {c : UpperInput} {cs : List Clause} (slow : Form 2)
    (h : PA ((cert cs).certified c)) : PA ((certBackend cs slow).certified c) := by
  apply Proof.gen
  let P := (cert cs).withGraph c
  let R := (certBackend cs slow).withGraph c
  refine P.elimO (.var 0) _ ?_ (Proof.fresh h)
  change Proof _ ((R.someO (n := 1) (.var 0)).lift.lift)
  rw [Form.lift, Form.lift, OutRel.sub_someO, OutRel.sub_someO]
  have a := Proof.here (P.atO (n := 3) (.var 2) (.var 1) (.var 0)) []
  exact R.introO _ (.var 1) (.var 0) (.pair (.fst a)
    (backend_intro (cs := cs) slow _ _ (.snd a)))

end LTF.B.Internal

import LTF.B.Invariant
import LTF.B.PrfForm

/-!
# A uniform object-language proof for the concrete Horn fragment

The actual input index and both generated numbers are shared between
the graph of the generator and the Horn verification formula. The
optional extension by a second disjunct does not require a deduction
about that disjunct.
-/
namespace LTF.B.Internal.Replay
open Laver.Arith X

variable {n : Nat} {Γ : Context n} {cs : List Clause}

theorem apply_extra (e : Unary) (h : extra e ∈ cs) (v : Vec 9 n)
    (hn : Proof Γ (Horn.prov cs (numbers.sub v))) :
    Proof Γ (Horn.prov cs
      (verified ((Circuit.schemeT e).sub v) ((expr Circuit.regs (two e)).sub v))) := by
  have a : Proof Γ (Horn.prov cs
      ((verified (Circuit.schemeT e) (expr Circuit.regs (two e))).sub v)) :=
    Horn.fire h v hn (Horn.zero _)
  rw [sub_verified] at a
  exact a

theorem ground_accept {p : Tape} {a : Fm}
    (h : ground (RecT.lit (n := 0) p a).packed ∈ cs) :
    PA (accepts cs (.num (tapeCode p)) (.num a.code)) :=
  accepts_intro (RecT.lit p a) _ (ground_rule h)

theorem base (c : UpperInput) :
    PA ((cert (catalogue c)).atO (.num 0) (.num (d c 0)) (.num (sigmaCode 0))) :=
  ground_accept (cs := catalogue c) (p := generate c 0) (a := instanceAt sigmaHat 0)
    (.head _)

theorem reach (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(safe (catalogue c)).atV i v] (Trace.reach machine i v) :=
  .fst (.here _ _)

theorem finish (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(safe (catalogue c)).atV i v]
      ((cert (catalogue c)).atO (next i)
        ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v)) := by
  let cs := catalogue c
  let h := Proof.here (live cs i v) []
  have last : ∀ r ∈ lastRules c, r ∈ cs := by
    intro r hr
    simp only [cs,catalogue,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))))
  have p := replay (endBlock c).typed v h.snd.fst (oldProof i v h) last
  have ext : extra embedding ∈ cs :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have mp : modus ∈ cs := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have q := apply_extra embedding ext v h.snd.fst
  change Proof _ (accepts cs ((Circuit.finalT c).sub v).tape
    ((expr Circuit.regs (goal sigmaHat)).sub v))
  apply accepts_intro
  rw [Circuit.finalT, sub_mpT]
  simp only [read, expr, sub_verified, sub_nodeT, List.map_cons, List.map_nil] at p
  exact mp_rule mp _ _ _ _ p q

/-- A closed PA proof of existence of the graph pair with its certificate. -/
theorem certified (c : UpperInput) :
    PA ((cert (catalogue c)).certified c) :=
  output_transport c (safe (catalogue c)) (cert (catalogue c)) (total c)
    (base c) (reach c) (finish c)

/-- The same witnesses remain accepted after adding any other branch. -/
theorem full (c : UpperInput) (slow : Form 2) :
    PA ((certBackend (catalogue c) slow).certified c) :=
  backend_certified slow (certified c)

theorem certificate_sound (c : UpperInput) (ρ : Env n) (p q : Term n) :
    (accepts (catalogue c) p q).eval ρ → Prf_TE (p.eval ρ) (q.eval ρ) = true :=
  accepts_sound (t := TE) (valid c) ρ p q

end LTF.B.Internal.Replay


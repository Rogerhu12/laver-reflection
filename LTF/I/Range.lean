import LTF.I.Scope
import LTF.I.Total

/-! The Horn rules for the ordinary translation preserve scope on
every derivation, independently of the chosen derivation of totality. -/
namespace LTF.I.Translate
open Laver.Arith Program B.Internal

private def Safe (x : Nat) : Prop :=
  match B.unNode x with
  | some (3,[_,d,_,z,p]) => Avoids p (except (outside d) z)
  | some (4,[_,d,p]) | some (5,[_,_,d,p]) => Avoids p (outside d)
  | some (6,[_,p]) => Avoids p (outside 0)
  | _ => True

private theorem root : Safe 0 := by simp [Safe]

private theorem result (r q : Nat) : Safe (B.node 6 [r,q]) ↔ Avoids q (outside 0) := by
  simp [Safe]

private theorem value_ok (ρ : Env 10) (a d j z p : T) :
    Safe ((value a d j z p).eval ρ) ↔ Builds ρ p (except (outside (d.eval ρ)) (z.eval ρ)) := by
  simp [Safe, Builds, value]

private theorem matrix_ok (ρ : Env 10) (a d p : T) :
    Safe ((matrix a d p).eval ρ) ↔ Builds ρ p (outside (d.eval ρ)) := by
  simp [Safe, Builds, matrix]

private theorem block_ok (ρ : Env 10) (k a d p : T) :
    Safe ((block k a d p).eval ρ) ↔ Builds ρ p (outside (d.eval ρ)) := by
  simp [Safe, Builds, block]

private theorem answer_ok (ρ : Env 10) (a p : T) :
    Safe ((nodeT 6 [a,p]).eval ρ) ↔ Builds ρ p (outside 0) := by
  simp [Safe, Builds]

private theorem step (d : T) (ρ : Env 10) (v : Nat)
    (h : except (outside (d.eval ρ)) ((name d).eval ρ) v) :
    outside ((next d).eval ρ) v := by
  change (v < 3 ∨ d.eval ρ + 3 ≤ v) ∧ v ≠ d.eval ρ + 3 at h
  change v < 3 ∨ d.eval ρ + 1 + 3 ≤ v
  omega

private theorem binary_safe (tag : Nat) (f : B.ArithGraph.Ternary) :
    Horn.Sound Safe (binary tag f) := by
  simp only [Horn.Sound, binary, two, value_ok]
  intro ρ hp hq
  apply Avoids.ex
  apply Avoids.ex
  apply Avoids.conj
  · exact hp.restrict (fun _ h => ⟨h.1.1.1,h.1.2⟩)
  apply Avoids.conj
  · exact hq.restrict (fun _ h => ⟨h.1.1.1,h.2⟩)
  exact Avoids.op f (fun _ h => h.1.2) (fun _ h => h.2) (fun _ h => h.1.1.2)

private theorem term_safe (c : Clause) (hc : c ∈ terms) : Horn.Sound Safe c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Horn.Sound, fact, value_ok]
    intro ρ _ _
    apply Avoids.eq _ (fun _ h => h.2)
    intro v h
    have h' := h.1
    change v < 3 ∨ ρ 1 + (ρ 0 + 1) + 3 ≤ v at h'
    change v ≠ ρ 1 + 3
    omega
  · simp only [Horn.Sound, fact, value_ok]
    intro ρ _ _
    exact Avoids.zero (fun _ h => h.2)
  · simp only [Horn.Sound, one, value_ok]
    intro ρ hp _
    apply Avoids.ex
    apply Avoids.conj
    · exact hp.restrict (fun _ h => ⟨h.1.1,h.2⟩)
    exact Avoids.succ (fun _ h => h.2) (fun _ h => h.1.2)
  · exact binary_safe _ _
  · exact binary_safe _ _
  · exact binary_safe _ _

private theorem relation_safe (tag : Nat) (rel : T → T → T)
    (hrel : ∀ {ρ : Env 10} {x y : T} {P : Nat → Prop},
      (∀ v, P v → v ≠ x.eval ρ) → (∀ v, P v → v ≠ y.eval ρ) → Builds ρ (rel x y) P) :
    Horn.Sound Safe (relation tag rel) := by
  simp only [Horn.Sound, relation, two, matrix_ok, value_ok]
  intro ρ hp hq
  apply Avoids.ex
  apply Avoids.ex
  apply Avoids.conj
  · exact hp.restrict (fun _ h => h.1)
  apply Avoids.conj
  · exact hq.restrict (fun _ h => ⟨h.1.1,h.2⟩)
  exact hrel (fun _ h => h.1.2) (fun _ h => h.2)

private theorem bounded_safe (u : Bool) : Horn.Sound Safe (bounded u) := by
  cases u <;> simp only [Horn.Sound, bounded, two, matrix_ok, value_ok,
    Bool.false_eq_true, ite_true, ite_false] <;> intro ρ hp hq
  all_goals
    apply Avoids.ex
    apply Avoids.conj hp
  · apply Avoids.ex
    apply Avoids.conj
    · exact Avoids.conj (Avoids.nat (fun _ h => h.2))
        (Avoids.mem (fun _ h => h.2) (fun _ h => h.1.2))
    exact hq.restrict (fun v h => step (.var 2) ρ v ⟨h.1.1,h.2⟩)
  · apply Avoids.all
    apply Avoids.imp
    · exact Avoids.conj (Avoids.nat (fun _ h => h.2))
        (Avoids.mem (fun _ h => h.2) (fun _ h => h.1.2))
    exact hq.restrict (fun v h => step (.var 2) ρ v ⟨h.1.1,h.2⟩)

private theorem formula_safe (c : Clause) (hc : c ∈ formulas) : Horn.Sound Safe c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact relation_safe _ _ Avoids.eq
  · exact relation_safe _ _ Avoids.mem
  · simp only [Horn.Sound, two, matrix_ok]
    exact fun _ hp hq => Avoids.imp hp hq
  · simp only [Horn.Sound, two, matrix_ok]
    exact fun _ hp hq => Avoids.conj hp hq
  · simp only [Horn.Sound, fact, matrix_ok]
    intro ρ _ _
    exact Avoids.neg (Avoids.all (Avoids.eq (fun _ h => h.2) (fun _ h => h.2)))
  · exact bounded_safe _
  · exact bounded_safe _
  · simp only [Horn.Sound, one, matrix_ok, block_ok]
    exact fun _ hp _ => hp
  · simp only [Horn.Sound, one, block_ok]
    intro ρ hp _
    apply Avoids.ex
    exact Avoids.conj (Avoids.nat (fun _ h => h.2)) (hp.restrict (step (.var 2) ρ))
  · simp only [Horn.Sound, one, block_ok, answer_ok]
    exact fun _ hp _ => hp

private theorem safe {x : Nat} (h : Horn.Derivation program x) : Safe x := by
  induction h with
  | zero => exact root
  | @applyRule c hc σ _ _ ih jh =>
    rcases List.mem_append.mp hc with h|h
    · exact term_safe c h σ ih jh
    · exact formula_safe c h σ ih jh

theorem ordinary_output {r q : Nat} (h : Horn.Derivation program (B.node 6 [r,q])) :
    ∃ p : B.Fm, q = p.code ∧ ∀ v, p.free v = false := by
  obtain ⟨p,e,k⟩ := (result r q).mp (safe h)
  exact ⟨p,e,fun v => k v (Nat.lt_or_ge v 3)⟩

end LTF.I.Translate

namespace LTF.I
open Laver.Arith

/-- B's actual parser succeeds and the output has no free set variables. -/
def SentenceCode (q : Nat) : Prop :=
  ∃ p : B.Fm, q = p.code ∧ B.Fm.decode q = some p ∧ ∀ v, p.free v = false

private theorem of_closed (p : B.Fm) (h : ∀ v, p.free v = false) :
    SentenceCode p.code :=
  ⟨p,rfl,B.Fm.decode_code p,h⟩

theorem ordinary_closed {r q : Nat} (h : A.Outer.denotes Translate.ordinary r q) :
    SentenceCode q := by
  obtain ⟨p,rfl,hp⟩ := Translate.ordinary_output ((Translate.ordinary_spec r q).mp h)
  exact of_closed p hp

/-- Totality on numeric inputs. All results of the graph must be sentences,
including results obtained by a different Horn derivation. -/
theorem ordinary_check {r : Nat} (h : A.formSigma1 r 0 = true) :
    (∃ q, A.Outer.denotes Translate.ordinary r q) ∧
    ∀ q, A.Outer.denotes Translate.ordinary r q → SentenceCode q := by
  refine ⟨?_, fun _ => ordinary_closed⟩
  obtain ⟨p,rfl⟩ := (A.formSigma1_iff _ _).mp h
  obtain ⟨q,hq⟩ := Translate.ordinaryTotal p
  exact ⟨q,(Translate.ordinary_spec _ _).mpr hq⟩

theorem translated_closed {r q : Nat} (h : translated r q) : SentenceCode q := by
  rcases h with ⟨k,_,rfl⟩ | ⟨_,h⟩
  · exact of_closed (B.translatePlug sigma k) (B.translatePlug_closed sigma k)
  · obtain ⟨p,rfl,hp⟩ := Translate.ordinary_output h
    exact of_closed p hp

theorem backend_closed {r q : Nat} (h : A.Outer.denotes fixedBackend.translate r q) :
    SentenceCode q :=
  translated_closed ((translation_spec _ _).mp h)

theorem backend_check {r : Nat} (h : A.formSigma1 r 0 = true) :
    (∃ q, A.Outer.denotes fixedBackend.translate r q) ∧
    ∀ q, A.Outer.denotes fixedBackend.translate r q → SentenceCode q := by
  refine ⟨?_, fun _ => backend_closed⟩
  obtain ⟨p,rfl⟩ := (A.formSigma1_iff _ _).mp h
  obtain ⟨q,hq⟩ := translateTotal p
  exact ⟨q,(translation_spec _ _).mpr hq⟩

theorem instance_check {b a : Nat} (h : A.formSigma1 b (A.Code.length a) = true) :
    (∃ q, A.Outer.denotes fixedBackend.translate (A.substCode b a) q) ∧
    ∀ q, A.Outer.denotes fixedBackend.translate (A.substCode b a) q → SentenceCode q :=
  backend_check (A.substCode_form h)

end LTF.I

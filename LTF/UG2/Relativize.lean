import LTF.UG2.Relation

/-! Relativization preserves each binder name. At a bounded quantifier
the guard already puts every candidate in the structure. -/
namespace LTF.UG2.Relativize
open LTF.C.Hilbert LTF.C.Hilbert.Formula

def rel (u : Nat) : Formula → Formula
  | .all i p => all i (imp (mem i u) (rel u p))
  | .imp p q => imp (rel u p) (rel u q)
  | .neg p => neg (rel u p)
  | .mem i j => mem i j
  | .eq i j => eq i j

variable {Γ : List Formula} {p q a b c d : Formula} {i j u : Nat}

def ident (p : Formula) : Seq Γ (iff p p) := Seq.pair (Seq.self p) (Seq.self p)

def negative (h : Seq Γ (iff p q)) : Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (h.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (h.first.weak.weak.mp Seq.top) Seq.top.weak))

def arrow (h : Seq Γ (iff p q)) (k : Seq Γ (iff a b)) : Seq Γ (iff (imp p a) (imp q b)) := by
  have f : Seq (q::imp p a::Γ) a := Seq.top.weak.mp (h.second.weak.weak.mp Seq.top)
  have g : Seq (p::imp q b::Γ) b := Seq.top.weak.mp (h.first.weak.weak.mp Seq.top)
  exact Seq.pair (k.first.weak.weak.mp f).intro.intro (k.second.weak.weak.mp g).intro.intro

def together (h : Seq Γ (iff p q)) (k : Seq Γ (iff a b)) : Seq Γ (iff (conj p a) (conj q b)) :=
  negative (arrow h (negative k))

def equiv (h : Seq Γ (iff p q)) (k : Seq Γ (iff a b)) : Seq Γ (iff (iff p a) (iff q b)) :=
  together (arrow h k) (arrow k h)

def every (i : Nat) (fr : Fresh i Γ) (h : Seq Γ (iff p q)) :
    Seq Γ (iff (all i p) (all i q)) := by
  have l : Seq (all i p::Γ) q := h.first.weak.mp Seq.top.spec
  have r : Seq (all i q::Γ) p := h.second.weak.mp Seq.top.spec
  exact Seq.pair (Seq.gen i l (fr.cons (by simp [occurs]))).intro
    (Seq.gen i r (fr.cons (by simp [occurs]))).intro

def bounded (i : Nat) (fr : Fresh i Γ) (t : Seq (a::Γ) (mem i u))
    (guard : Seq (mem i u::Γ) (iff a b)) (test : Seq (a::Γ) (iff p q)) :
    Seq Γ (iff (all i (imp a p)) (all i (imp (mem i u) (imp b q)))) := by
  apply every i fr
  apply Seq.pair
  · let Δ := b::mem i u::imp a p::Γ
    have k : Seq Δ (imp a p) := Seq.top.weak.weak
    have z : Seq Δ a := (guard.intro.weak.weak.weak.mp Seq.top.weak).second.mp Seq.top
    have w := (test.intro.weak.weak.weak.mp z).first.mp (k.mp z)
    exact w.intro.intro.intro
  · let Δ := a::imp (mem i u) (imp b q)::Γ
    have k : Seq Δ (imp (mem i u) (imp b q)) := Seq.top.weak
    have z := t.intro.weak.weak.mp (Seq.top : Seq Δ a)
    have m := (guard.intro.weak.weak.mp z).first.mp Seq.top
    have w := (test.intro.weak.weak.mp Seq.top).second.mp ((k.mp z).mp m)
    exact w.intro.intro

def boundedEx (i : Nat) (fr : Fresh i Γ) (t : Seq (a::Γ) (mem i u))
    (guard : Seq (mem i u::Γ) (iff a b)) (test : Seq (a::Γ) (iff p q)) :
    Seq Γ (iff (ex i (conj a p)) (neg (all i (imp (mem i u) (neg (conj b q)))))) := by
  apply negative
  apply every i fr
  apply Seq.pair
  · let Δ := conj b q::mem i u::neg (conj a p)::Γ
    have z : Seq Δ (conj b q) := Seq.top
    have m := (guard.intro.weak.weak.weak.mp Seq.top.weak).second.mp z.first
    have n := (test.intro.weak.weak.weak.mp m).second.mp z.second
    exact (Seq.deny (Seq.pair m n) Seq.top.weak.weak).intro.intro
  · let Δ := conj a p::imp (mem i u) (neg (conj b q))::Γ
    have z : Seq Δ (conj a p) := Seq.top
    have w : Seq Δ (imp (mem i u) (neg (conj b q))) := Seq.top.weak
    have d := t.intro.weak.weak.mp z.first
    have m := (guard.intro.weak.weak.mp d).first.mp z.first
    have n := (test.intro.weak.weak.mp z.first).first.mp z.second
    exact (Seq.deny (Seq.pair m n) (w.mp d)).intro

def boundedTwo (i j : Nat) (f : Fresh i Γ) (g : Fresh j Γ)
    (l : Seq (a::Γ) (mem i u)) (r : Seq (a::Γ) (mem j u))
    (ok : (mem i u).occurs j = false) (e : Seq (a::Γ) (iff p q)) :
    Seq Γ (iff (all i (all j (imp a p)))
      (all i (imp (mem i u) (all j (imp (mem j u) (imp a q)))))) := by
  apply every i f
  apply Seq.pair
  · let Δ := a::mem j u::mem i u::all j (imp a p)::Γ
    have z : Seq Δ (all j (imp a p)) := Seq.top.weak.weak.weak
    have k := (e.intro.weak.weak.weak.weak.mp Seq.top).first.mp (z.spec.mp Seq.top)
    have h := Seq.gen j k.intro.intro
      ((g.cons (by simp [occurs])).cons ok)
    exact h.intro.intro
  · let Δ := a::imp (mem i u) (all j (imp (mem j u) (imp a q)))::Γ
    have z : Seq Δ (imp (mem i u) (all j (imp (mem j u) (imp a q)))) := Seq.top.weak
    have v := (z.mp (l.intro.weak.weak.mp Seq.top)).spec
    have w := (v.mp (r.intro.weak.weak.mp Seq.top)).mp Seq.top
    have k := (e.intro.weak.weak.mp Seq.top).second.mp w
    exact (Seq.gen j k.intro (g.cons (by simp only [occurs] at ok ⊢; simp [ok]))).intro

end LTF.UG2.Relativize

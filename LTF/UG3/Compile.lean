import LTF.UG3.BuildCode
import LTF.UG3.Slots

/-! Build an internal code for a formula with any finite number of
    names. The continuation receives one concrete internal code and
    the Hilbert derivations of its constructors. All code variables
    are eliminated again before returning to the original context. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Slots (name)
set_option maxRecDepth 8192

structure Inclusion (Γ Δ : List Formula) where
  use : ∀ {p}, Seq Γ p → Seq Δ p

variable {Γ Δ Ω : List Formula} {n : Nat}

def add (Γ : List Formula) (r : Formula) : Inclusion Γ (r::Γ) := ⟨fun h => h.weak⟩
def Inclusion.thenDo (e : Inclusion Γ Δ) (f : Inclusion Δ Ω) : Inclusion Γ Ω :=
  ⟨fun h => f.use (e.use h)⟩

structure Indices (Γ : List Formula) (n : Nat) where
  slot : ∀ i, i < n → Seq Γ (mem (name i) 6)
  eqn : Seq Γ (license 0 6 6)
  member : Seq Γ (license 1 6 6)
  arrow : Seq Γ (license 3 7 7)
  binder : Seq Γ (license 4 6 7)
  negative : Seq Γ unaryLicense

def Indices.extend (d : Indices Γ n) (e : Inclusion Γ Δ) : Indices Δ n :=
  ⟨fun i hi => e.use (d.slot i hi), e.use d.eqn, e.use d.member,
    e.use d.arrow, e.use d.binder, e.use d.negative⟩

inductive Coded (Γ : List Formula) : Formula → Nat → Type where
  | equality {i j c} (high : 80 ≤ c) (d : Seq Γ (built 0 c (name i) (name j))) :
      Coded Γ (eq i j) c
  | membership {i j c} (high : 80 ≤ c) (d : Seq Γ (built 1 c (name i) (name j))) :
      Coded Γ (mem i j) c
  | denied {p a c} (high : 80 ≤ c) (d : Seq Γ (builtNot c a)) (t : Coded Γ p a) :
      Coded Γ (neg p) c
  | arrow {p q a b c} (high : 80 ≤ c) (d : Seq Γ (built 3 c a b))
      (l : Coded Γ p a) (r : Coded Γ q b) : Coded Γ (imp p q) c
  | binder {i p a c} (high : 80 ≤ c) (d : Seq Γ (built 4 c (name i) a))
      (t : Coded Γ p a) : Coded Γ (all i p) c

variable {i j k a b c : Nat} {p q : Formula}

def Coded.member (t : Coded Γ p c) : Seq Γ (mem c 7) := by
  cases t with
  | equality _ d | membership _ d | denied _ d _ | arrow _ d _ _ | binder _ d _ => exact d.first

theorem Coded.high (t : Coded Γ p c) : 80 ≤ c := by
  cases t <;> assumption

def Coded.extend {p : Formula} {c : Nat} (t : Coded Γ p c) (e : Inclusion Γ Δ) : Coded Δ p c := by
  cases t with
  | equality hi d => exact .equality hi (e.use d)
  | membership hi d => exact .membership hi (e.use d)
  | denied hi d u => exact .denied hi (e.use d) (Coded.extend u e)
  | arrow hi d l r => exact .arrow hi (e.use d) (Coded.extend l e) (Coded.extend r e)
  | binder hi d u => exact .binder hi (e.use d) (Coded.extend u e)
termination_by structural t

private theorem highName (i : Nat) : 80 ≤ name i := by unfold name; omega

private def withBinary {x y : Nat} (hx : x < 10) (hy : y < 10) (ha : 80 ≤ a) (hb : 80 ≤ b)
    (d : Seq Γ (license k x y)) (l : Seq Γ (mem a x)) (r : Seq Γ (mem b y))
    (f : ∀ c, 80 ≤ c → Seq (built k c a b::Γ) q) : Seq Γ q := by
  let z := max (max a b) (max q.bound (ceiling Γ)) + 1
  have h : Seq Γ (ex z (built k z a b)) :=
    create hx hy ha hb (by unfold z; omega) (by unfold z; omega) d l r
  exact Seq.obtainEx h (f z (by unfold z; omega))
    (above (by unfold z; omega)) (outside (by unfold z; omega))

private def withNot (ha : 80 ≤ a) (d : Seq Γ unaryLicense) (m : Seq Γ (mem a 7))
    (f : ∀ c, 80 ≤ c → Seq (builtNot c a::Γ) q) : Seq Γ q := by
  let z := max a (max q.bound (ceiling Γ)) + 1
  have h : Seq Γ (ex z (builtNot z a)) := createNot ha (by unfold z; omega) d m
  exact Seq.obtainEx h (f z (by unfold z; omega))
    (above (by unfold z; omega)) (outside (by unfold z; omega))

def compileCode {Γ : List Formula} {n : Nat} {q : Formula} (p : Formula) (h : p.bound ≤ n) (d : Indices Γ n)
    (f : ∀ (Δ : List Formula) c, Inclusion Γ Δ → Coded Δ p c → Seq Δ q) :
    Seq Γ q := by
  cases p with
  | eq i j =>
    simp only [bound] at h
    apply withBinary (by decide) (by decide) (highName i) (highName j) d.eqn
      (d.slot i (by omega)) (d.slot j (by omega))
    intro c hc
    exact f _ c (add _ _) (.equality hc Seq.top)
  | mem i j =>
    simp only [bound] at h
    apply withBinary (by decide) (by decide) (highName i) (highName j) d.member
      (d.slot i (by omega)) (d.slot j (by omega))
    intro c hc
    exact f _ c (add _ _) (.membership hc Seq.top)
  | neg p =>
    apply compileCode p h d
    intro Δ a e x
    apply withNot x.high (e.use d.negative) x.member
    intro c hc
    exact f _ c (e.thenDo (add _ _)) (.denied hc Seq.top (x.extend (add _ _)))
  | imp p r =>
    simp only [bound] at h
    apply compileCode p (by omega) d
    intro Δ a e x
    apply compileCode (Γ := Δ) r (by omega) (d.extend e)
    intro Ω b g y
    have k := e.thenDo g
    apply withBinary (by decide) (by decide) x.high y.high (k.use d.arrow)
      (g.use x.member) y.member
    intro c hc
    exact f _ c (k.thenDo (add _ _))
      (.arrow hc Seq.top (x.extend (g.thenDo (add _ _))) (y.extend (add _ _)))
  | all i p =>
    simp only [bound] at h
    apply compileCode p (by omega) d
    intro Δ a e x
    apply withBinary (by decide) (by decide) (highName i) x.high (e.use d.binder)
      (e.use (d.slot i (by omega))) x.member
    intro c hc
    exact f _ c (e.thenDo (add _ _)) (.binder hc Seq.top (x.extend (add _ _)))
termination_by structural p

end LTF.UG3.Arity

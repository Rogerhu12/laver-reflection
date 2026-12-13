import LTF.UG3.Understand
import LTF.UG3.ReadAtoms
import LTF.UG3.Relativize

/-! Correctness of arbitrary finite syntax, on both sides of the
    elementary comparison. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinates (Assigned replace)

structure State (Γ : List Formula) (n v r s : Nat) where
  rules : Laws Γ v r
  move : Changes v
  idx : Indices Γ n
  apart : Distinct Γ n
  hs : Valid s
  tuple : Seq Γ (maps s 6 v)

structure Names (vals : Nat → Nat) (z length : Nat) where
  cap : Nat
  below : ∀ i, vals i ≤ cap
  safe : ∀ i, Valid (vals i)
  clear : ∀ i, vals i < z ∨ z + length ≤ vals i

variable {Γ : List Formula} {n v r s c i j a b k y t z : Nat} {p q : Formula} {vals : Nat → Nat}

def Names.shorten {l m : Nat} (d : Names vals z l) (h : m ≤ l) : Names vals z m :=
  ⟨d.cap,d.below,d.safe,fun i => by have := d.clear i; omega⟩

def Names.extend {m : Nat} (d : Names vals z (m+1)) (i : Nat)
    (hy : 80 ≤ y) (h : d.cap < y) (u : z + m < y) :
    Names (replace vals i y) (z+1) m := by
  refine ⟨y,?_,?_,?_⟩
  · intro j
    have := d.below j
    by_cases e : i = j <;> simp [replace,e] <;> omega
  · intro j
    by_cases e : i = j
    · simpa [replace,e] using high hy
    · simpa [replace,e] using d.safe j
  · intro j
    have := d.clear j
    by_cases e : i = j <;> simp [replace,e] <;> omega

def State.next (d : State Γ n v r s) (ht : Valid t)
    (w : Seq (branch v s k y t::Γ) (branch v s k y t)) :
    State (branch v s k y t::Γ) n v r t :=
  ⟨d.rules.extend (add _ _),d.move,d.idx.extend (add _ _),
    fun i j a b e => (d.apart i j a b e).weak,ht,w.first⟩

def Decode (p : Formula) := ∀ {Γ : List Formula} {n v r s c z : Nat} {vals : Nat → Nat},
  p.bound ≤ n → v < z → State Γ n v r s → Names vals z (depth p) →
  Coded Γ p c → Assigned Γ s Slots.name vals p →
  Seq Γ (iff (query r c s) (realize v z vals p))

private def eqStep (i j : Nat) : Decode (eq i j) := by
  intro Γ n v r s c z vals h _ d m t w
  simp only [bound] at h
  cases t with
  | equality hc g =>
    have a := high (named i)
    have b := high (named j)
    have x := d.idx.slot i (by omega)
    have y := d.idx.slot j (by omega)
    have l := invoke d.rules.identityRuleAt (identityRuleUniform d.rules.hv d.rules.hr)
      d.hs a b (high hc) d.hs
    have u := (l.mp d.tuple).mp (Seq.pair x (Seq.pair y g.second))
    have k := equalAtTest d.hs a b (m.safe i) (m.safe j) x y d.tuple.first.second
      (w i (by simp [occurs])) (w j (by simp [occurs]))
    exact link u k

private def memStep (i j : Nat) : Decode (mem i j) := by
  intro Γ n v r s c z vals h _ d m t w
  simp only [bound] at h
  cases t with
  | membership hc g =>
    have a := high (named i)
    have b := high (named j)
    have x := d.idx.slot i (by omega)
    have y := d.idx.slot j (by omega)
    have l := invoke d.rules.memberRuleAt (memberRuleUniform d.rules.hv d.rules.hr)
      d.hs a b (high hc) d.hs
    have u := (l.mp d.tuple).mp (Seq.pair x (Seq.pair y g.second))
    have k := memberAtTest d.hs a b (m.safe i) (m.safe j) x y d.tuple.first.second
      (w i (by simp [occurs])) (w j (by simp [occurs]))
    exact link u k

private def negStep (ih : Decode p) : Decode (neg p) := by
  intro Γ n v r s c z vals h vz d m t w
  cases t with
  | denied hc g x =>
    have l := invoke d.rules.deniedRuleAt (deniedRuleUniform d.rules.hv d.rules.hr)
      d.hs (high x.high) d.hs (high hc) d.hs
    have u := (l.mp d.tuple).mp (Seq.pair x.member g.second)
    exact link u (Relativize.reverse (ih h vz d m x w))

private def impStep (ih : Decode p) (jh : Decode q) : Decode (imp p q) := by
  intro Γ n v r s c z vals h vz d m t w
  simp only [bound] at h
  cases t with
  | arrow hc g x y =>
    have l := invoke d.rules.arrowRuleAt (arrowRuleUniform d.rules.hv d.rules.hr)
      d.hs (high x.high) (high y.high) (high hc) d.hs
    have u := (l.mp d.tuple).mp (Seq.pair x.member (Seq.pair y.member g.second))
    have a := ih (by omega) vz d (m.shorten (Nat.le_max_left _ _)) x (Coordinates.left w)
    have b := jh (by omega) vz d (m.shorten (Nat.le_max_right _ _)) y (Coordinates.right w)
    exact link u (Relativize.arrow a b.weak)

private def bodyStep (ih : Decode p) (h : p.bound ≤ n) (hi : i < n) (vz : v < z)
    (d : State Γ n v r s) (m : Names vals z (depth p + 1))
    (t : Coded Γ p a) (w : Assigned Γ s Slots.name vals (all i p)) :
    Seq Γ (iff (ranging v r s (Slots.name i) a) (realize v z vals (all i p))) := by
  let y := ceiling Γ + s + Slots.name i + a + z + depth p + m.cap + 81
  let l := y+1
  have yl : y < l := Nat.lt_succ_self _
  have hy : 80 ≤ y := by unfold y; omega
  have ly : m.cap < y := by unfold y; omega
  have zy : z + depth p < y := by unfold y; omega
  have ht := high (by omega : 80 ≤ l)
  let Δ := branch v s (Slots.name i) y l::Γ
  have b : Seq Δ (branch v s (Slots.name i) y l) := Seq.top
  have q := d.next ht b
  have j := m.extend i hy ly zy
  have u := reassigned h hi d.hs ht m.safe q.apart b.second.first b.second.second
    (Coordinates.weaken w)
  have g := ih h (by omega : v < z+1) q j (t.extend (add _ _)) u
  have f : ∀ j, vals j < y := fun j => Nat.lt_of_le_of_lt (m.below j) ly
  have r0 := d.rules.hv
  have no : ∀ j, l ≠ replace vals i y j := by
    intro r
    have e := f r
    by_cases b : i = r <;> simp [replace,b] <;> omega
  have f0 := absent p (z+1) (by omega : l ≠ v) no
  have z0 : ∀ j, vals j ≠ z := fun j => by have := m.clear j; omega
  have y0 : ceiling Γ ≤ y := by unfold y; omega
  have read := universal d.move r0 d.rules.hr d.hs (named i) t.high
    (show s < y by unfold y; omega) (by unfold y; omega) (by unfold y; omega) yl d.tuple
    (d.idx.slot i hi) g (above (by omega)) (above y0) f0
  exact back (i := i) (p := p) (vals := vals) read vz zy z0 f

private def allStep (i : Nat) (ih : Decode p) : Decode (all i p) := by
  intro Γ n v r s c z vals h vz d m t w
  simp only [bound] at h
  cases t with
  | binder hc g x =>
    have l := invoke d.rules.binderRuleAt (binderRuleUniform d.rules.hv d.rules.hr)
      d.hs (high (named i)) (high x.high) (high hc) d.hs
    have u := (l.mp d.tuple).mp (Seq.pair (d.idx.slot i (by omega)) (Seq.pair x.member g.second))
    exact link u (bodyStep ih (by omega) (by omega) vz d m x w)

def decode (p : Formula) : Decode p := by
  cases p with
  | eq i j => exact eqStep i j
  | mem i j => exact memStep i j
  | neg p => exact negStep (decode p)
  | imp p q => exact impStep (decode p) (decode q)
  | all i p => exact allStep i (decode p)
termination_by structural p

end LTF.UG3.Arity

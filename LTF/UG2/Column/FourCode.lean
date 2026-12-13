/- Adapted for the G14 column construction from LTF/UG3/FourCode.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.ThreeTruth
import LTF.UG2.Column.Four

/-! One internal code, tested in both truth relations. Slots 20, 21, 23
    and 24 in the language denote values with names 31 through 34 in
    the open deduction. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def slot (i : Nat) : Nat := match i with
  | 31 => 20
  | 32 => 21
  | 33 => 23
  | _ => 24
def Name (i : Nat) : Prop := i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34
inductive SlotCase : Nat → Type where
  | first : SlotCase 31
  | second : SlotCase 32
  | third : SlotCase 33
  | fourth : SlotCase 34

def slotCase (i : Nat) (hi : Name i) : SlotCase i := by
  by_cases a : i = 31
  · exact a.symm ▸ SlotCase.first
  by_cases b : i = 32
  · exact b.symm ▸ SlotCase.second
  by_cases c : i = 33
  · exact c.symm ▸ SlotCase.third
  have d : i = 34 := Or.resolve_left (Or.resolve_left (Or.resolve_left hi a) b) c
  exact d.symm ▸ SlotCase.fourth

def marks (s : Nat) := conj (query s 20 31) (conj (query s 21 32)
  (conj (query s 23 33) (query s 24 34)))
def env (v s : Nat) := conj (maps s 6 v) (marks s)
def scope (p : Formula) := all 10 (all 31 (all 32 (all 33 (all 34 p))))
def evalAt (v r c : Nat) (p : Formula) :=
  scope (imp (env v 10) (iff (query r c 10) p))
def codeAt (c : Nat) (p q : Formula) :=
  conj (mem c 7) (conj (evalAt 3 8 c p) (evalAt 4 9 c q))
def coded (p q : Formula) := ex 52 (codeAt 52 p q)
def frame := conj Four.axes system
abbrev Proves (p q : Formula) := Rule frame (coded p q)

/-- Stop the alpha comparison when the renamed outer binders have
    been traversed. The remaining matrices must agree literally. -/
def changeBinders {n : Nat} {Γ : List Formula} {p q : Formula}
    (a : Seq Γ p) (ok : Alpha.check n p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound n p q ok)).mp a

def clear (p : Formula) := [10,31,32,33,34].all (fun i => !p.occurs i)

def close {a p : Formula} (d : Seq [a] p) (ok : clear a = true) : Seq [a] (scope p) := by
  unfold clear at ok
  have hf := List.all_eq_true.mp ok
  have h10 : a.occurs 10 = false := by simpa using hf 10 (by decide)
  have h31 : a.occurs 31 = false := by simpa using hf 31 (by decide)
  have h32 : a.occurs 32 = false := by simpa using hf 32 (by decide)
  have h33 : a.occurs 33 = false := by simpa using hf 33 (by decide)
  have h34 : a.occurs 34 = false := by simpa using hf 34 (by decide)
  exact Seq.gen 10 (Seq.gen 31 (Seq.gen 32 (Seq.gen 33 (Seq.gen 34 d
    (by simp [Fresh,h34])) (by simp [Fresh,h33])) (by simp [Fresh,h32]))
    (by simp [Fresh,h31])) (by simp [Fresh,h10])

def getSlot {i : Nat} (hi : Name i) : Rule Four.axes (mem (slot i) 6) := by
  have h : Seq [Four.axes] Four.axes := Seq.top
  cases (slotCase i hi)
  · exact h.first.intro.proof
  · exact h.second.first.intro.proof
  · exact h.second.second.first.intro.proof
  · exact h.second.second.second.first.intro.proof

def getValue (s : Nat) {i : Nat} (hi : Name i) : Rule (marks s) (query s (slot i) i) := by
  have h : Seq [marks s] (marks s) := Seq.top
  cases (slotCase i hi)
  · exact h.first.intro.proof
  · exact h.second.first.intro.proof
  · exact h.second.second.first.intro.proof
  · exact h.second.second.second.intro.proof

def chain {Γ : List Formula} {p q r : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def arrow {Γ : List Formula} {a b p q : Formula} (u : Seq Γ (iff a p))
    (v : Seq Γ (iff b q)) : Seq Γ (iff (imp a b) (imp p q)) := by
  have l : Seq (p::imp a b::Γ) (imp a b) := Seq.top.weak
  have r : Seq (a::imp p q::Γ) (imp p q) := Seq.top.weak
  exact Seq.pair (Seq.intro (Seq.intro (v.first.weak.weak.mp
    (l.mp (u.second.weak.weak.mp Seq.top)))))
    (Seq.intro (Seq.intro (v.second.weak.weak.mp
      (r.mp (u.first.weak.weak.mp Seq.top)))))

private def implication (v r : Nat) (p q : Formula) := conj (truth v r)
  (conj (need 3 7 7) (conj (evalAt v r 50 p) (evalAt v r 51 q)))

private def infer (v r : Nat) (p q : Formula) (ok : clear (implication v r p q) = true) :
    Rule (implication v r p q) (evalAt v r 52 (imp p q)) := by
  let a := implication v r p q
  let Γ := [env v 10,a]
  have h : Seq Γ a := Seq.top.weak
  have e : Seq Γ (env v 10) := Seq.top
  have d := (h.first.spec.mp e.first).second.first.spec.spec.spec.mp h.second.first
  have u := h.second.second.first.spec.spec.spec.spec.spec.mp e
  have w := h.second.second.second.spec.spec.spec.spec.spec.mp e
  exact (close (chain d (arrow u w)).intro ok).intro.proof

structure Join (p q p' q' : Formula) : Prop where
  left : Alpha.check 2 (coded p q) (ex 50 (codeAt 50 p q)) = true
  right : Alpha.check 2 (coded p' q') (ex 51 (codeAt 51 p' q')) = true
  firstFree : (coded (imp p p') (imp q q')).occurs 50 = false
  secondFree : (coded (imp p p') (imp q q')).occurs 51 = false
  atLeft : (codeAt 50 p q).occurs 51 = false
  outLeft : (codeAt 50 p q).occurs 52 = false
  outRight : (codeAt 51 p' q').occurs 52 = false
  lower : clear (implication 3 8 p p') = true
  upper : clear (implication 4 9 q q') = true

def combine {p q p' q' : Formula} (a : Proves p q) (b : Proves p' q')
    (ok : Join p q p' q') : Proves (imp p p') (imp q q') := by
  have h : Seq [frame] frame := Seq.top
  have l := changeBinders ((Seq.mp.liftTree a).mp h) ok.left
  have r := changeBinders ((Seq.mp.liftTree b).mp h) ok.right
  have d : Seq [frame] (coded (imp p p') (imp q q')) := by
    apply Seq.obtainEx l _ (fresh (by decide)) ok.firstFree
    apply Seq.obtainEx r.weak _ (Fresh.cons (fresh (by decide)) ok.atLeft) ok.secondFree
    apply Seq.obtainEx (Seq.mp.liftTree (tagExists 3)) _
      (Fresh.cons (Fresh.cons (fresh (by decide)) ok.outLeft) ok.outRight) (by simp [coded,ex,occurs])
    let Γ := [tag 3 52 50 51,codeAt 51 p' q',codeAt 50 p q,frame]
    have x : Seq Γ (codeAt 50 p q) := Seq.top.weak.weak
    have y : Seq Γ (codeAt 51 p' q') := Seq.top.weak
    have f : Seq Γ system := h.second.weak.weak.weak
    have t : Seq Γ (need 3 7 7) := Seq.pair x.first (Seq.pair y.first Seq.top)
    have m := f.first.first.second.first.spec.spec.spec.mp t
    have u := (Seq.mp.liftTree (infer 3 8 p p' ok.lower)).mp
      (Seq.pair f.second.first (Seq.pair t (Seq.pair x.second.first y.second.first)))
    have v := (Seq.mp.liftTree (infer 4 9 q q' ok.upper)).mp
      (Seq.pair f.second.second (Seq.pair t (Seq.pair x.second.second y.second.second)))
    exact Seq.witness 52 (Seq.pair m (Seq.pair u v))
  exact d.intro.proof

end LTF.UG2.Column.Three

import LTF.UD1.Value

/-! Transfer a bounded quantifier in either polarity. A universal input
is used only after evaluating its guard. A new existential output has
to pass both naturalness and the actual translated comparison. -/
namespace LTF.UD1.View
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def below (x : Nat) := ex 146 (ex 144
  (conj (eq x 146) (conj (evalAt 1 144) (mem 146 144))))
def atIndex (x : Nat) := conj (nt x) (below x)

private def facts := conj (eq 120 146) (conj (evalAt 1 144) (mem 146 144))

def readBound : Map sizeHyp (below 120) (mem 120 70) := by
  have d : Seq [below 120,sizeHyp] (mem 120 70) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [facts, ex 144 facts, below 120, sizeHyp]
    have a : Seq Γ facts := Seq.top
    have h : Seq Γ sizeHyp := Seq.top.weak.weak.weak
    have e := ((Seq.mp.liftTree sizeBack).mp h).mp a.second.first
    have m : Seq Γ (mem 146 70) := eqMove e a.second.second rfl
    have n : Seq (neg (mem 120 70)::Γ) (neg (mem 146 70)) :=
      eqMove a.first.weak (Seq.top (p := neg (mem 120 70))) rfl
    exact Seq.raa m.weak n
  exact d.intro.intro.proof

def showBound : Map sizeHyp (mem 120 70) (atIndex 120) := by
  let Γ := [mem 120 70,sizeHyp]
  have h : Seq Γ sizeHyp := Seq.top.weak
  have m : Seq Γ (mem 120 70) := Seq.top
  have u : Seq Γ (imp (naturalAt 70) (down 70)) :=
    (Seq.mp.liftTree membersNatural).inst 70 (by decide +kernel)
  have n : Seq Γ (nt 120) := Alpha.convert
    ((u.mp (Alpha.convert h.first (by decide +kernel))).spec.mp m) (by decide +kernel)
  have g : Seq Γ (imp (eq 70 144) (evalAt 1 144)) := (Seq.mp.liftTree sizeForward).mp h
  have sg : Seq Γ (imp (eq 70 70) (evalAt 1 70)) :=
    (Seq.gen 144 g (fresh (by decide +kernel))).inst 70 (by decide +kernel)
  have e : Seq Γ (ex 144 (conj (eq 120 120) (conj (evalAt 1 144) (mem 120 144)))) := by
    apply Seq.deny (Seq.pair (Seq.ax (.refl 120)) (Seq.pair (sg.mp (Seq.ax (.refl 70))) m)).weak
    let k := all 144 (neg (conj (eq 120 120) (conj (evalAt 1 144) (mem 120 144))))
    exact (Seq.top : Seq (k::Γ) k).inst 70 (by decide +kernel)
  have t : Seq Γ (below 120) := by
    apply Seq.deny e.weak
    let k := all 146 (neg (ex 144 facts))
    exact (Seq.top : Seq (k::Γ) k).inst 120 (by decide +kernel)
  exact (Seq.pair n t).intro.intro.proof

def universal (i : Nat) (p : Formula) := all i (imp (nt i) (imp (below i) p))
def existential (i : Nat) (p : Formula) := guarded i (nt i) (conj (below i) p)
def every (i : Nat) (p : Formula) := all i (imp (mem i 70) p)
def someIndex (i : Nat) (p : Formula) := ex i (conj (mem i 70) p)

variable {a b : Formula}

def underUniversal (i : Nat) (f : sizeHyp.occurs i = false)
    (k : Map sizeHyp (below i) (mem i 70)) (u : Map sizeHyp a b) :
    Map sizeHyp (every i a) (universal i b) :=
  thenMap (bind i f (arr k u)) (liftRule (introGuard i _ _))

def underExistential (i : Nat) (f : sizeHyp.occurs i = false)
    (k : Map sizeHyp (mem i 70) (atIndex i)) (u : Map sizeHyp a b) :
    Map sizeHyp (someIndex i a) (existential i b) := by
  have t : Rule (conj (atIndex i) b) (conj (nt i) (conj (below i) b)) := by
    have h : Seq [conj (atIndex i) b] (conj (atIndex i) b) := Seq.top
    exact (Seq.pair h.first.first (Seq.pair h.first.second h.second)).intro.proof
  exact thenMap (someAt i f (thenMap (pair k u) (liftRule t)))
    (liftRule (inward i _ _))

def allRead : Rule sizeHyp (all 120 (imp (below 120) (mem 120 70))) :=
  (Seq.gen 120 (show Seq [sizeHyp] (imp (below 120) (mem 120 70)) from ⟨readBound⟩)
    (fresh (by decide +kernel))).intro.proof

def allShow : Rule sizeHyp (all 120 (imp (mem 120 70) (atIndex 120))) :=
  (Seq.gen 120 (show Seq [sizeHyp] (imp (mem 120 70) (atIndex 120)) from ⟨showBound⟩)
    (fresh (by decide +kernel))).intro.proof

def read120 : Map sizeHyp (below 120) (mem 120 70) := by
  have h : Seq [sizeHyp] (all 120 (imp (below 120) (mem 120 70))) := ⟨allRead⟩
  exact (recast (b:=imp (below 120) (mem 120 70)) (h.inst 120 (by decide +kernel)) (by decide +kernel)).intro.proof

def read121 : Map sizeHyp (below 121) (mem 121 70) := by
  have h : Seq [sizeHyp] (all 120 (imp (below 120) (mem 120 70))) := ⟨allRead⟩
  exact (recast (b:=imp (below 121) (mem 121 70)) (h.inst 121 (by decide +kernel)) (by decide +kernel)).intro.proof

def read122 : Map sizeHyp (below 122) (mem 122 70) := by
  have h : Seq [sizeHyp] (all 120 (imp (below 120) (mem 120 70))) := ⟨allRead⟩
  exact (recast (b:=imp (below 122) (mem 122 70)) (h.inst 122 (by decide +kernel)) (by decide +kernel)).intro.proof
def show122 : Map sizeHyp (mem 122 70) (atIndex 122) := by
  have h : Seq [sizeHyp] (all 120 (imp (mem 120 70) (atIndex 120))) := ⟨allShow⟩
  exact (recast (b:=imp (mem 122 70) (atIndex 122)) (h.inst 122 (by decide +kernel)) (by decide +kernel)).intro.proof

def show123 : Map sizeHyp (mem 123 70) (atIndex 123) := by
  have h : Seq [sizeHyp] (all 120 (imp (mem 120 70) (atIndex 120))) := ⟨allShow⟩
  exact (recast (b:=imp (mem 123 70) (atIndex 123)) (h.inst 123 (by decide +kernel)) (by decide +kernel)).intro.proof

def show124 : Map sizeHyp (mem 124 70) (atIndex 124) := by
  have h : Seq [sizeHyp] (all 120 (imp (mem 120 70) (atIndex 120))) := ⟨allShow⟩
  exact (recast (b:=imp (mem 124 70) (atIndex 124)) (h.inst 124 (by decide +kernel)) (by decide +kernel)).intro.proof

def show125 : Map sizeHyp (mem 125 70) (atIndex 125) := by
  have h : Seq [sizeHyp] (all 120 (imp (mem 120 70) (atIndex 120))) := ⟨allShow⟩
  exact (recast (b:=imp (mem 125 70) (atIndex 125)) (h.inst 125 (by decide +kernel)) (by decide +kernel)).intro.proof

def show126 : Map sizeHyp (mem 126 70) (atIndex 126) := by
  have h : Seq [sizeHyp] (all 120 (imp (mem 120 70) (atIndex 120))) := ⟨allShow⟩
  exact (recast (b:=imp (mem 126 70) (atIndex 126)) (h.inst 126 (by decide +kernel)) (by decide +kernel)).intro.proof

#print axioms readBound
#print axioms showBound
end LTF.UD1.View

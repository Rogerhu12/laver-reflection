import LTF.UD1.IterExtension
import LTF.C.Growth

/-! Construction of a finite function with the range and uniqueness
tests required by a B history. Setting the first index to the empty
set and taking a successor step are separate proof trees. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

def item (w y i a : Nat) := conj (le i y) (conj (N a) (K w i a))
def clean (f y : Nat) := all 161 (imp (mem 161 f) (ex 162 (ex 163 (item 161 y 162 163))))
def fiber (f i a : Nat) := conj (cell f i a) (all 112 (imp (cell f i 112) (eq 112 a)))
def single (f y : Nat) := all 110 (imp (le 110 y) (ex 111 (fiber f 110 111)))
def valid (f y : Nat) := conj (clean f y) (single f y)

private def inside : Rule (clean 130 4) (all 111 (imp (cell 130 5 111) (le 5 4))) := by
  have c : Seq [clean 130 4] (clean 130 4) := Seq.top
  have t : Seq [clean 130 4] (imp (mem 113 130) (ex 162 (ex 163 (item 113 4 162 163)))) :=
    c.inst 113 (by decide)
  have z : Seq [clean 130 4] (imp (K 113 162 163) (imp (K 113 5 111)
      (conj (eq 162 5) (eq 163 111)))) :=
    (((((Seq.mp.liftTree coordinates).inst 113 (by decide)).inst 162
      (by decide)).inst 163 (by decide)).inst 5 (by decide)).inst 111 (by decide)
  have d : Seq [cell 130 5 111,clean 130 4] (le 5 4) := by
    let w := conj (mem 113 130) (K 113 5 111)
    let Γ := [cell 130 5 111,clean 130 4]
    have u : Seq Γ (ex 113 w) := Alpha.convert (Seq.top : Seq Γ (cell 130 5 111)) (by decide)
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have m : Seq (w::Γ) w := Seq.top
    apply Seq.obtainEx (t.weak.weak.mp m.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := item 113 4 162 163::ex 163 (item 113 4 162 163)::w::Γ
    have a : Seq Δ (item 113 4 162 163) := Seq.top
    have v := (z.weak.weak.weak.weak.mp a.second.second).mp m.second.weak.weak
    exact eqMove v.first a.first (by decide)
  exact (Seq.gen 111 d.intro (fresh (by decide))).intro.proof

private def oldBound : Rule (succAt 4 5) (neg (le 5 4)) := by
  have n : Seq [succAt 4 5] (neg (mem 5 5)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 5 (by decide)
  have a : Seq [succAt 4 5] (iff (mem 5 5) (le 5 4)) :=
    (Seq.top (p := succAt 4 5)).inst 5 (by decide)
  exact (Seq.deny (a.second.weak.mp Seq.top) n.weak).intro.proof

def pre := conj (extension 5) (conj (succAt 4 5) (conj (valid 130 4) (N 142)))

def atEnd : Rule pre (fiber 160 5 142) := by
  have h : Seq [pre] pre := Seq.top
  have k : Seq [pre] (imp (cell 160 5 112)
      (either (cell 130 5 112) (conj (eq 5 5) (eq 112 142)))) :=
    (h.first.second.second.first.inst 5 (by decide)).inst 112 (by decide)
  have e : Seq [pre] (imp (cell 130 5 112) (le 5 4)) :=
    ((Seq.mp.liftTree inside).mp h.second.second.first.first).inst 112 (by decide)
  have u := (Seq.mp.liftTree oldBound).mp h.second.first
  have z : Seq [pre] (neg (cell 130 5 112)) := Seq.deny (e.weak.mp Seq.top) u.weak
  have v : Seq [cell 160 5 112,pre] (eq 112 142) :=
    ((k.weak.mp Seq.top).mp z.weak).second
  exact (Seq.pair h.first.first (Seq.gen 112 v.intro (fresh (by decide)))).intro.proof

def before := all 110 (all 111 (imp (le 110 4)
  (imp (cell 160 110 111) (cell 130 110 111))))

def earlier : Rule pre before := by
  have h : Seq [pre] pre := Seq.top
  have u := (Seq.mp.liftTree oldBound).mp h.second.first
  have k : Seq [pre] (imp (cell 160 110 111)
      (either (cell 130 110 111) (conj (eq 110 5) (eq 111 142)))) :=
    (h.first.second.second.first.inst 110 (by decide)).inst 111 (by decide)
  have t : Seq [cell 160 110 111,le 110 4,pre] (cell 130 110 111) := by
    apply Seq.raa _ u.weak.weak.weak
    let Δ := [neg (cell 130 110 111),cell 160 110 111,le 110 4,pre]
    have e : Seq Δ (conj (eq 110 5) (eq 111 142)) := (k.weak.weak.weak.mp Seq.top.weak).mp Seq.top
    exact eqMove e.first Seq.top.weak.weak (by decide)
  exact (Seq.gen 110 (Seq.gen 111 t.intro.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def oldFiber : Rule pre (imp (mem 110 5) (ex 111 (fiber 160 110 111))) := by
  have h : Seq [pre] pre := Seq.top
  have a : Seq [pre] (iff (mem 110 5) (le 110 4)) := h.second.first.inst 110 (by decide)
  have k : Seq [pre] (imp (cell 130 110 111) (cell 160 110 111)) :=
    (h.first.second.first.inst 110 (by decide)).inst 111 (by decide)
  have x : Seq [pre] (imp (le 110 4) (imp (cell 160 110 112) (cell 130 110 112))) :=
    ((Seq.mp.liftTree earlier).mp h).spec.inst 112 (by decide)
  have j : Seq [mem 110 5,pre] (le 110 4) := a.first.weak.mp Seq.top
  have m := h.second.second.first.second.spec.weak.mp j
  have t : Seq [mem 110 5,pre] (ex 111 (fiber 160 110 111)) := by
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    let Δ := [fiber 130 110 111,mem 110 5,pre]
    have f : Seq Δ (fiber 130 110 111) := Seq.top
    have z : Seq (cell 160 110 112::Δ) (eq 112 111) :=
      f.second.spec.weak.mp ((x.weak.mp j).weak.weak.mp Seq.top)
    exact Seq.witness 111 (Seq.pair (k.weak.weak.mp f.first)
      (Seq.gen 112 z.intro (fresh (by decide))))
  exact t.intro.intro.proof

private def atLast : Rule pre (imp (eq 110 5) (ex 111 (fiber 160 110 111))) := by
  have h : Seq [pre] pre := Seq.top
  have s : Seq [pre] (imp (eq 110 5) (eq 5 110)) :=
    ((Seq.mp.liftTree reverseEq).inst 110 (by decide)).inst 5 (by decide)
  have d : Seq [eq 110 5,pre] (fiber 160 110 142) :=
    eqMove (s.weak.mp Seq.top) ((Seq.mp.liftTree atEnd).mp h).weak (by decide)
  have t : Seq [eq 110 5,pre] (ex 111 (fiber 160 110 111)) := give 142 d (by decide) rfl
  exact t.intro.intro.proof

def extendedSingle : Rule pre (single 160 5) := by
  have h : Seq [pre] pre := Seq.top
  have t : Seq [le 110 5,pre] (ex 111 (fiber 160 110 111)) :=
    splitOr Seq.top (((Seq.mp.liftTree oldFiber).mp h).weak.weak.mp Seq.top)
      (((Seq.mp.liftTree atLast).mp h).weak.weak.mp Seq.top)
  exact (Seq.gen 110 t.intro (fresh (by decide))).intro.proof

def acceptable (y : Nat) := ex 162 (ex 163 (item 161 y 162 163))

private def oldItem : Rule (succAt 4 5) (imp (acceptable 4) (acceptable 5)) := by
  have s : Seq [succAt 4 5] (iff (mem 162 5) (le 162 4)) :=
    (Seq.top (p := succAt 4 5)).inst 162 (by decide)
  have t : Seq [acceptable 4,succAt 4 5] (acceptable 5) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := [item 161 4 162 163,ex 163 (item 161 4 162 163),acceptable 4,succAt 4 5]
    have p : Seq Δ (item 161 4 162 163) := Seq.top
    have m := s.second.weak.weak.weak.mp p.first
    exact Seq.witness 162 (Seq.witness 163 (Seq.pair (Seq.intro (Seq.boom m.weak Seq.top)) p.second))
  exact t.intro.intro.proof

def extendedClean : Rule pre (clean 160 5) := by
  have h : Seq [pre] pre := Seq.top
  have a := ((Seq.mp.liftTree oldItem).mp h.second.first)
  have t : Seq [mem 161 160,pre] (acceptable 5) := by
    apply splitOr (h.first.second.second.second.spec.weak.mp Seq.top)
    · exact a.weak.weak.mp (h.second.second.first.first.spec.weak.weak.mp Seq.top)
    · let Δ := [K 161 5 142,mem 161 160,pre]
      have v : Seq Δ (item 161 5 5 142) := Seq.pair (Seq.intro (Seq.ax (.refl 5)))
        (Seq.pair h.second.second.second.weak.weak Seq.top)
      have p : Seq Δ (ex 163 (item 161 5 5 163)) := give 142 v (by decide) rfl
      exact give 5 p (by decide) rfl
  exact (Seq.gen 161 t.intro (fresh (by decide))).intro.proof

def extensionValid : Rule pre (valid 160 5) := both extendedClean extendedSingle

#print axioms extensionValid
end LTF.UD1.Iteration

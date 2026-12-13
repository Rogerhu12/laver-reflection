import LTF.UD1.Two

/-! Functional comparison of two arbitrary successful readings of
the same power. Both occurrences may have their own numeral witness. -/
namespace LTF.UD1.Powers
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def power (a b c : Fin 160) := OpenB.read (B.ArithGraph.exponentiation a b c)
private def line := conj (nat 142) (conj (power 140 141 142)
  (all 143 (imp (power 140 141 143) (eq 142 143))))

def outputs : Rule powLaw (imp (power 140 141 144) (imp (power 140 141 145) (eq 144 145))) := by
  let Γ := [power 140 141 145,power 140 141 144,powLaw]
  have l : Seq Γ powLaw := Seq.top.weak.weak
  have x : Seq Γ (power 140 141 144) := Seq.top.weak
  have y : Seq Γ (power 140 141 145) := Seq.top
  have z : Seq Γ (ex 142 line) := l.spec.spec.mp (Seq.pair x.first x.second.first)
  have d : Seq Γ (eq 144 145) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq (line::Γ) line := Seq.top
    have a : Seq (line::Γ) (imp (power 140 141 144) (eq 142 144)) :=
      w.second.second.inst 144 (by decide +kernel)
    have b : Seq (line::Γ) (imp (power 140 141 145) (eq 142 145)) :=
      w.second.second.inst 145 (by decide +kernel)
    exact eqMove (a.mp x.weak) (b.mp y.weak) rfl
  exact d.intro.intro.intro.proof


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def other := conj (two 140) (power 140 141 144)
private def chosen := conj (two 158) (power 158 141 145)

private def moveTwo : Rule (pow2 141 144) (ex 140 other) := by
  have h : Seq [pow2 141 144] (pow2 141 144) := Seq.top
  have d : Seq [pow2 141 144] (ex 140 other) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := conj (two 158) (power 158 141 144)::[pow2 141 144]
    have u : Seq Γ (conj (two 158) (power 158 141 144)) := Seq.top
    apply Seq.deny u.weak
    let p := all 140 (neg other)
    exact exactAt ((Seq.top : Seq (p::Γ) p).inst 158 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

def comparison := all 141 (all 144 (all 145
  (imp (pow2 141 144) (imp (pow2 141 145) (eq 144 145)))))

def comparePowers : Rule powLaw comparison := by
  let Γ := [chosen,other,powLaw]
  have h : Seq Γ powLaw := Seq.top.weak.weak
  have a : Seq Γ other := Seq.top.weak
  have b : Seq Γ chosen := Seq.top
  have e := ((Seq.mp.liftTree twoSame).mp b.first).mp a.first
  have y : Seq Γ (power 140 141 145) :=
    exactAt (eqMove e b.second (by decide +kernel)) (by decide +kernel)
  have d := (((Seq.mp.liftTree outputs).mp h).mp a.second).mp y
  have u := OpenB.hide 158 d (fresh (by decide +kernel)) (by decide +kernel)
  have v := OpenB.hide 140 u.intro (fresh (by decide +kernel)) (by decide +kernel)
  have w : Seq [pow2 141 144,powLaw] (imp (pow2 141 145) (eq 144 145)) :=
    v.intro.weak.mp ((Seq.mp.liftTree moveTwo).mp Seq.top)
  have r := Seq.gen 145 w.intro (fresh (by decide +kernel))
  exact (Seq.gen 141 (Seq.gen 144 r (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def atLevel : Rule powLaw (all 144 (imp (pow2 1 144) (imp (pow2 1 70) (eq 144 70)))) := by
  have h : Seq [powLaw] comparison := ⟨comparePowers⟩
  have t : Seq [powLaw] (all 144 (all 145
      (imp (pow2 1 144) (imp (pow2 1 145) (eq 144 145))))) :=
    exactAt (h.inst 1 (by decide +kernel)) (by decide +kernel)
  have a : Seq [powLaw] (imp (pow2 1 144) (imp (pow2 1 70) (eq 144 70))) :=
    exactAt (t.spec.inst 70 (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 144 a (fresh (by decide +kernel))).intro.proof

def atInput : Rule powLaw (all 144 (imp (pow2 0 144) (imp (pow2 0 72) (eq 144 72)))) := by
  have h : Seq [powLaw] comparison := ⟨comparePowers⟩
  have t : Seq [powLaw] (all 144 (all 145
      (imp (pow2 0 144) (imp (pow2 0 145) (eq 144 145))))) :=
    exactAt (h.inst 0 (by decide +kernel)) (by decide +kernel)
  have a : Seq [powLaw] (imp (pow2 0 144) (imp (pow2 0 72) (eq 144 72))) :=
    exactAt (t.spec.inst 72 (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 144 a (fresh (by decide +kernel))).intro.proof

#print axioms comparePowers
end LTF.UD1.Powers

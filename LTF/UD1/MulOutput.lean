import LTF.UD1.GraphStep

/-! A successful graph has natural output. Two successful readings
with the same arguments give the same set. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulOutput
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (mul)
open GraphStep (castSeq)

def check (a b c d : Fin 160) := imp (mul a b c)
  (conj (N c) (imp (mul a b d) (eq c d)))

private def point := conj (nat 142) (conj (mul 140 141 142)
  (all 143 (imp (mul 140 141 143) (eq 142 143))))

private def usePoint : Rule point (check 140 141 144 145) := by
  let Γ := [mul 140 141 144,point]
  have h : Seq Γ point := Seq.top.weak
  have p : Seq Γ (mul 140 141 144) := Seq.top
  have m : Seq Γ (N 142) := Alpha.convert h.first (by decide +kernel)
  have a : Seq Γ (imp (mul 140 141 144) (eq 142 144)) :=
    castSeq (h.second.second.inst 144 (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (imp (mul 140 141 145) (eq 142 145)) :=
    castSeq (h.second.second.inst 145 (by decide +kernel)) (by decide +kernel)
  have e := a.mp p
  have n : Seq Γ (N 144) := castSeq (eqMove e m (by decide +kernel)) (by decide +kernel)
  have t : Seq (mul 140 141 145::Γ) (eq 144 145) :=
    eqMove e.weak (b.weak.mp Seq.top) rfl
  exact (Seq.pair n t.intro).intro.intro.proof

private def witness : Rule mulLaw (check 140 141 144 145) := by
  let Γ := [mul 140 141 144,mulLaw]
  have h : Seq Γ mulLaw := Seq.top.weak
  have p : Seq Γ (mul 140 141 144) := Seq.top
  have e : Seq Γ (ex 142 point) := h.spec.spec.mp (Seq.pair p.first p.second.first)
  have s := (Seq.mp.liftTree (forgetOne 142 (by decide +kernel) usePoint)).mp e
  exact (s.mp p).intro.intro.proof

private def general : Rule mulLaw (all 140 (all 141 (all 144 (all 145
    (check 140 141 144 145))))) := by
  have h : Seq [mulLaw] (check 140 141 144 145) := ⟨witness⟩
  have t := Seq.gen 145 h (fresh (by decide +kernel))
  have v := Seq.gen 144 t (fresh (by decide +kernel))
  exact (Seq.gen 140 (Seq.gen 141 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def outputs := all 151 (all 152 (all 153 (all 154 (check 151 152 153 154))))
def derive : Rule mulLaw outputs := by
  have h : Seq [mulLaw] (all 140 (all 141 (all 144 (all 145
      (check 140 141 144 145))))) := ⟨general⟩
  have d : Seq [mulLaw] (check 151 152 153 154) :=
    castSeq ((((h.inst 151 (by decide +kernel)).inst 152 (by decide +kernel)).inst 153
      (by decide +kernel)).inst 154 (by decide +kernel)) (by decide +kernel)
  have t := Seq.gen 154 d (fresh (by decide +kernel))
  have v := Seq.gen 153 t (fresh (by decide +kernel))
  exact (Seq.gen 151 (Seq.gen 152 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

#print axioms derive
end LTF.UD1.MulOutput

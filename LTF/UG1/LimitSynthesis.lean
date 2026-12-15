import LTF.UG1.LimitLanguage

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps)

/-- Slots 61–66 test the implication y ∈ a → ¬(x ∈ a → x ∈ y).
Negating its universal closure in y gives the extension test at 68.
The last instruction binds x. -/
def program (f : Nat → Op → Formula) :=
  conj (f 61 (atom 23 20))
    (conj (f 62 (atom 21 20))
    (conj (f 63 (atom 21 23))
    (conj (f 64 (arr 62 63))
    (conj (f 65 (notAt 64))
    (conj (f 66 (arr 61 65))
    (conj (f 67 (univ 23 66))
    (conj (f 68 (notAt 67))
    ((f 69 (univ 21 68))))))))))
def names := [61,62,63,64,65,66,67,68,69]
def compiled := program node
def equations (v t : Nat) := program (law v t)
def available := conj (conj (mem 68 7) (mem 69 7))
  (conj (equations 3 8) (equations 4 9))

def compileRows : Rule compiled available := by
  have h : Seq [compiled] compiled := Seq.top
  have n61 := h.first
  have n62 := h.second.first
  have n63 := h.second.second.first
  have n64 := h.second.second.second.first
  have n65 := h.second.second.second.second.first
  have n66 := h.second.second.second.second.second.first
  have n67 := h.second.second.second.second.second.second.first
  have n68 := h.second.second.second.second.second.second.second.first
  have n69 := h.second.second.second.second.second.second.second.second
  have r3 : Seq [compiled] (equations 3 8) :=
    Seq.pair n61.second.first
      (Seq.pair n62.second.first
      (Seq.pair n63.second.first
      (Seq.pair n64.second.first
      (Seq.pair n65.second.first
      (Seq.pair n66.second.first
      (Seq.pair n67.second.first
      (Seq.pair n68.second.first
      (n69.second.first))))))))
  have r4 : Seq [compiled] (equations 4 9) :=
    Seq.pair n61.second.second
      (Seq.pair n62.second.second
      (Seq.pair n63.second.second
      (Seq.pair n64.second.second
      (Seq.pair n65.second.second
      (Seq.pair n66.second.second
      (Seq.pair n67.second.second
      (Seq.pair n68.second.second
      (n69.second.second))))))))
  exact (Seq.pair (Seq.pair n68.first n69.first) (Seq.pair r3 r4)).intro.proof

def synthesis : Rule (conj slots constructors) (Height.block names compiled) := by
  let Γ60 := [conj slots constructors]
  have h : Seq Γ60 (conj slots constructors) := Seq.top
  have s20 := h.first.first
  have s21 := h.first.second.first
  have s23 := h.first.second.second.first
  have f61 : Seq Γ60 (imp (conj (mem 23 6) (mem 20 6)) (ex 53 (node 53 (atom 23 20)))) :=
    (h.second.first.inst 23 (by decide +kernel)).inst 20 (by decide +kernel)
  have f62 : Seq Γ60 (imp (conj (mem 21 6) (mem 20 6)) (ex 53 (node 53 (atom 21 20)))) :=
    (h.second.first.inst 21 (by decide +kernel)).inst 20 (by decide +kernel)
  have f63 : Seq Γ60 (imp (conj (mem 21 6) (mem 23 6)) (ex 53 (node 53 (atom 21 23)))) :=
    (h.second.first.inst 21 (by decide +kernel)).inst 23 (by decide +kernel)
  have f64 : Seq Γ60 (imp (conj (mem 62 7) (mem 63 7)) (ex 53 (node 53 (arr 62 63)))) :=
    (h.second.second.first.inst 62 (by decide +kernel)).inst 63 (by decide +kernel)
  have f65 : Seq Γ60 (imp (mem 64 7) (ex 53 (node 53 (notAt 64)))) :=
    h.second.second.second.first.inst 64 (by decide +kernel)
  have f66 : Seq Γ60 (imp (conj (mem 61 7) (mem 65 7)) (ex 53 (node 53 (arr 61 65)))) :=
    (h.second.second.first.inst 61 (by decide +kernel)).inst 65 (by decide +kernel)
  have f67 : Seq Γ60 (imp (conj (mem 23 6) (mem 66 7)) (ex 53 (node 53 (univ 23 66)))) :=
    (h.second.second.second.second.inst 23 (by decide +kernel)).inst 66 (by decide +kernel)
  have f68 : Seq Γ60 (imp (mem 67 7) (ex 53 (node 53 (notAt 67)))) :=
    h.second.second.second.first.inst 67 (by decide +kernel)
  have f69 : Seq Γ60 (imp (conj (mem 21 6) (mem 68 7)) (ex 53 (node 53 (univ 21 68)))) :=
    (h.second.second.second.second.inst 21 (by decide +kernel)).inst 68 (by decide +kernel)
  have d : Seq Γ60 (Height.block names compiled) := by
    have c61 : Seq Γ60 (ex 61 (node 61 (atom 23 20))) :=
      fastRename (f61.mp
        (Seq.pair s23 s20)) (by decide +kernel)
    apply Seq.obtainEx c61 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ61 := node 61 (atom 23 20)::Γ60
    have n61 : Seq Γ61 (node 61 (atom 23 20)) := Seq.top
    have c62 : Seq Γ61 (ex 62 (node 62 (atom 21 20))) :=
      fastRename (f62.weak.mp
        (Seq.pair s21.weak s20.weak)) (by decide +kernel)
    apply Seq.obtainEx c62 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ62 := node 62 (atom 21 20)::Γ61
    have n62 : Seq Γ62 (node 62 (atom 21 20)) := Seq.top
    have c63 : Seq Γ62 (ex 63 (node 63 (atom 21 23))) :=
      fastRename (f63.weak.weak.mp
        (Seq.pair s21.weak.weak s23.weak.weak)) (by decide +kernel)
    apply Seq.obtainEx c63 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ63 := node 63 (atom 21 23)::Γ62
    have n63 : Seq Γ63 (node 63 (atom 21 23)) := Seq.top
    have c64 : Seq Γ63 (ex 64 (node 64 (arr 62 63))) :=
      fastRename (f64.weak.weak.weak.mp
        (Seq.pair n62.first.weak n63.first)) (by decide +kernel)
    apply Seq.obtainEx c64 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ64 := node 64 (arr 62 63)::Γ63
    have n64 : Seq Γ64 (node 64 (arr 62 63)) := Seq.top
    have c65 : Seq Γ64 (ex 65 (node 65 (notAt 64))) :=
      fastRename (f65.weak.weak.weak.weak.mp
        n64.first) (by decide +kernel)
    apply Seq.obtainEx c65 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ65 := node 65 (notAt 64)::Γ64
    have n65 : Seq Γ65 (node 65 (notAt 64)) := Seq.top
    have c66 : Seq Γ65 (ex 66 (node 66 (arr 61 65))) :=
      fastRename (f66.weak.weak.weak.weak.weak.mp
        (Seq.pair n61.first.weak.weak.weak.weak n65.first)) (by decide +kernel)
    apply Seq.obtainEx c66 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ66 := node 66 (arr 61 65)::Γ65
    have n66 : Seq Γ66 (node 66 (arr 61 65)) := Seq.top
    have c67 : Seq Γ66 (ex 67 (node 67 (univ 23 66))) :=
      fastRename (f67.weak.weak.weak.weak.weak.weak.mp
        (Seq.pair s23.weak.weak.weak.weak.weak.weak n66.first)) (by decide +kernel)
    apply Seq.obtainEx c67 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ67 := node 67 (univ 23 66)::Γ66
    have n67 : Seq Γ67 (node 67 (univ 23 66)) := Seq.top
    have c68 : Seq Γ67 (ex 68 (node 68 (notAt 67))) :=
      fastRename (f68.weak.weak.weak.weak.weak.weak.weak.mp
        n67.first) (by decide +kernel)
    apply Seq.obtainEx c68 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ68 := node 68 (notAt 67)::Γ67
    have n68 : Seq Γ68 (node 68 (notAt 67)) := Seq.top
    have c69 : Seq Γ68 (ex 69 (node 69 (univ 21 68))) :=
      fastRename (f69.weak.weak.weak.weak.weak.weak.weak.weak.mp
        (Seq.pair s21.weak.weak.weak.weak.weak.weak.weak.weak n68.first)) (by decide +kernel)
    apply Seq.obtainEx c69 _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ69 := node 69 (univ 21 68)::Γ68
    have n69 : Seq Γ69 (node 69 (univ 21 68)) := Seq.top
    have w : Seq Γ69 compiled :=
      Seq.pair n61.weak.weak.weak.weak.weak.weak.weak.weak
        (Seq.pair n62.weak.weak.weak.weak.weak.weak.weak
        (Seq.pair n63.weak.weak.weak.weak.weak.weak
        (Seq.pair n64.weak.weak.weak.weak.weak
        (Seq.pair n65.weak.weak.weak.weak
        (Seq.pair n66.weak.weak.weak
        (Seq.pair n67.weak.weak
        (Seq.pair n68.weak
        (n69))))))))
    exact Seq.witness 61 (Seq.witness 62 (Seq.witness 63 (Seq.witness 64 (Seq.witness 65 (Seq.witness 66 (Seq.witness 67 (Seq.witness 68 (Seq.witness 69 (w)))))))))
  exact d.intro.proof

end LTF.UG1.Limit

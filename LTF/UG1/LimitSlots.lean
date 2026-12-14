import LTF.UG1.LimitParts

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps)

def slots := conj (mem 20 6) (conj (mem 21 6) (conj (mem 23 6)
  (conj (neg (eq 20 21)) (conj (neg (eq 20 23)) (conj (neg (eq 21 23))
    (all 24 (imp (mem 24 6) (imp (neg (eq 24 20)) (imp (neg (eq 24 21)) (eq 24 23))))))))))
def three := ex 20 (ex 21 (ex 23 (ex 6 (conj (Statement.inductiveAtZero.change 0 6) slots))))
def vals (v a x y : Nat) := conj (mem a v) (conj (mem x v) (mem y v))
def entries (s a x y : Nat) :=
  conj (query s 20 a) (conj (query s 21 x) (query s 23 y))
def tuple (v s a x y : Nat) := conj (maps s 6 v) (entries s a x y)
def supplies := imp slots (imp (vals 50 51 52 53) (ex 54 (tuple 50 54 51 52 53)))

end LTF.UG1.Limit

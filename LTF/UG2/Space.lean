import LTF.UG2.Certificate
import LTF.UG2.Stable

/-! Closure properties of the ambient rank used in G14. A rectangle
only needs an envelope, with no minimality condition on that envelope.
The large rank contains the original domain, which bounds the finite
codes for each internally natural arity. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Height (D)

def successors (u : Nat) := all 61 (imp (mem 61 u)
  (all 62 (imp (succAt 61 62) (mem 62 u))))
def covers (a b c : Nat) := all 64 (all 65
  (imp (conj (mem 64 a) (mem 65 b)) (EntryCanon.query c 64 65)))
def rectangles (u : Nat) := all 61 (all 62 (imp (conj (mem 61 u) (mem 62 u))
  (ex 63 (conj (mem 63 u) (covers 61 62 63)))))
def space (u : Nat) := conj (Stable.closed u) (conj (successors u) (rectangles u))
def stages (u : Nat) := all 61 (all 62 (imp (mem 61 u)
  (imp (Small.rank 61 62) (mem 62 u))))
def room (u : Nat) := conj (space u) (conj (stages u) (mem D u))

end LTF.UG2.Absolute

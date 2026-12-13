import LTF.D.Window

/-! Concrete trial checker. The two live slots are (realization, length minus one).
The realization is a cons list. Fixed-width digit blocks inside it allow random
access to a table, a path and its columns, with no division function in PA. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num mul pow)

set_option maxRecDepth 4096

namespace Supply
variable {n : Nat}

/-- Read X[i], X[i+1] and impose R, with slots (second, first). -/
def adjacent (D X i : Term n) (R : Form (n+2)) : Form n :=
  .ex (.ex (.and (readF D.lift.lift X.lift.lift i.lift.lift (var 1))
    (.and (readF D.lift.lift X.lift.lift (Laver.Arith.next i.lift.lift) (var 0)) R)))

def column (H s U : Term n) : Form n :=
  below H (adjacent s.lift U.lift (var 0) (.lt (var 1) (var 0)))

def orbit (H s M B : Term n) : Form n :=
  .and (readF s B (num 0) (num 0))
    (below H (adjacent s.lift B.lift (var 0)
      (actionF s.lift.lift.lift M.lift.lift.lift (num 1) (var 1) (var 0))))

/-- Variable 1 is the source head, 0 is its top. No restriction on
the witnesses beyond the one for an edge out of the base. -/
def edge (H s M U V : Term n) : Form n :=
  .ex (.ex (.and (readF s.lift.lift U.lift.lift (num 0) (var 1))
    (.and (readF s.lift.lift U.lift.lift H.lift.lift (var 0))
      (.and (.ex (.and (readF s.lift.lift.lift V.lift.lift.lift (num 0) (var 0))
                (.lt (var 1) (var 0))))
        (witnessesF H.lift.lift s.lift.lift M.lift.lift (var 1) U.lift.lift V.lift.lift)))))

def radix (s H : Term n) := pow s (Laver.Arith.next H)

/-- Every column 0..len is good and accessible from B. -/
def usable (len H s M B X : Term n) : Form n :=
  below (Laver.Arith.next len) (.ex (.and
    (readF (radix s.lift.lift H.lift.lift) X.lift.lift (var 1) (var 0))
    (.and (column H.lift.lift s.lift.lift (var 0))
      (edge H.lift.lift s.lift.lift M.lift.lift B.lift.lift (var 0)))))

def moved (H s M P U V : Term n) : Form n :=
  .and (edge H s M U V) (below (Laver.Arith.next H)
    (hitF s.lift M.lift P.lift U.lift V.lift (var 0)))

/-- P moves all H+1 coordinates on each of the len consecutive pairs. -/
def chain (len H s M P X : Term n) : Form n :=
  below len (adjacent (radix s.lift H.lift) X.lift (var 0)
    (moved H.lift.lift.lift s.lift.lift.lift M.lift.lift.lift
      P.lift.lift.lift (var 1) (var 0)))

def tableOK (s M : Term n) : Form n :=
  .and (.lt (num 0) s) (.and (.lt (num 1) (two s))
    (.and (.lt M (pow (Laver.Arith.next (two s)) (mul (two s) (two s))))
      (validF (two s) M).toForm))

structure Fields (n : Nat) where
  w : Window n
  B : Term n
  X : Term n
  predH : Term n
  z : Term n
  count : Term n

/-- Fields of z: s, H, M, B, P, X, left cell, right cell. M is a table
certificate. B and each column use base s. X uses base s^(H+1).
The two bands' auxiliary top digits are absent from the output. -/
def Fields.code (f : Fields n) :=
  let w := f.w
  consT w.s (consT w.H (consT w.M (consT f.B (consT w.P (consT f.X w.pairCode)))))

def Fields.facts (f : Fields n) : Form n :=
  let w := f.w
  let len := Laver.Arith.next f.count
  let bounds := Form.and (.lt (num 5) w.H) (.and (.lt f.count w.H) (.eq (Laver.Arith.next f.predH) w.H))
  let endpoints := Form.and (readF w.s f.B f.predH w.prev)
    (.and (readF w.s f.B w.H w.base) (readF (radix w.s w.H) f.X (num 0) w.T))
  let path := Form.and (usable len w.H w.s w.M f.B f.X)
    (chain len w.H w.s w.M w.P f.X)
  .and bounds (.and (tableOK w.s w.M) (.and endpoints
    (.and (column w.H w.s f.B) (.and (orbit w.H w.s w.M f.B) path))))

def Fields.common (f : Fields n) : Form n := .and (.eq f.z f.code) f.facts

def Fields.checked (f : Fields n) := Form.and f.common f.w.result
def Fields.source (f : Fields n) := Form.and f.common f.w.input

theorem Fields.project (f : Fields n) : Proof [] (.imp f.source f.checked) := by
  have h := Proof.here f.source []
  exact .intro (.pair h.fst (f.w.extract h.snd))

def hide (n : Nat) : (k : Nat) → Form (n+k) → Form n
  | 0, p => p
  | k+1, p => hide n k (.ex p)

theorem hideImp (n k : Nat) {p q : Form (n+k)} (h : Proof [] (.imp p q)) :
    Proof [] (.imp (hide n k p) (hide n k q)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [hide, hide]
    exact ih (mapEx h)

/-- After hiding 31 fields, z is in slot 0 and count in slot 1. -/
def slots : Fields 33 :=
  ⟨⟨var 27, var 26, var 25, var 24, var 23, var 22, var 21, var 20,
    ⟨var 19,var 18,var 17,var 16,var 15,var 14,var 13,var 12,var 11,var 10⟩,
    ⟨var 9,var 8,var 7,var 6,var 5,var 4,var 3,var 2,var 1,var 0⟩⟩,
    var 28, var 29, var 30, var 31, var 32⟩

def trial : Form 2 := hide 2 31 slots.checked
def source : Form 2 := hide 2 31 slots.source

theorem localProjection : Proof [] (.imp source trial) :=
  hideImp 2 31 (p := slots.source) (q := slots.checked) slots.project

end Supply
end LTF.D.Internal

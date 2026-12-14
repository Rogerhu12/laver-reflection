import LTF.U1.Boundary
import LTF.C.FastAlpha

/-! G02. The tested predicate combines nonemptiness and absence of a
last member. The two transfer directions concern the same embedding. -/
namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def rename {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : Alpha.check 72 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 72 p q e)).mp d

def fastRename {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q e)).mp d

def witnessAt {Γ : List Formula} {p : Formula} {i : Nat} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def extend (x a : Nat) := ex 72 (conj (mem 72 a) (imp (mem x a) (mem x 72)))
def full (a : Nat) := all 71 (extend 71 a)
def forward (j : Nat) := all 26 (all 28
  (imp (query j 26 28) (imp (full 26) (full 28))))
def backward (j : Nat) := all 26 (all 28 (all 70 (all 73
  (imp (conj (query j 26 28) (query j 70 73)) (imp (extend 73 28) (extend 70 26))))))
def transfer (j : Nat) := conj (forward j) (backward j)

def fixes := all 20 (imp (mem 20 89) (query 86 20 20))
def first := all 28 (imp (mem 28 82) (imp (query 86 89 28) (mem 89 28)))
def initial := conj (vacuous 88) (query 87 88 89)
def single := Coordinate.single 87 93
def pred := all 24 (all 25 (imp (succAt 24 25) (imp (mem 25 93)
  (conj (mem 24 93) (all 26 (imp (query 87 25 26)
    (ex 27 (conj (query 87 24 27) (query 86 27 26)))))))))
def ranged := all 30 (all 33 (imp (query 87 30 33) (mem 33 82)))
def input := conj (conj first fixes) (conj (conj initial single) (conj pred ranged))

def endData := conj (mem 95 82) (conj (mem 27 82) (conj (mem 90 82)
  (conj (full 95) (conj (full 27) (full 90)))))

def test (k : Nat) := imp (mem k 93) (all 26 (imp (query 87 k 26)
  (all 28 (imp (mem 28 82) (imp (query 86 26 28) (full 26))))))
def conclusion := Induction.result (test 0)
def endInput := conj seed (conj (transfer 86) (conj input conclusion))

/-- Split the construction before the two formula evaluations and
the ordinal induction. All component arguments are pure ZF trees. -/
def assemble (a : Rule seed (transfer 86)) (b : Rule seed input)
    (i : Rule (conj (transfer 86) input) conclusion) (e : Rule endInput endData)
    (o : Rule (conj seed endData) limits) : Rule seed limits :=
  let s := U1.both a b
  let t := U1.both a (U1.both b (U1.cut s i))
  U1.cut (U1.keep (U1.cut (U1.keep t) e)) o

end LTF.UG1.Limit

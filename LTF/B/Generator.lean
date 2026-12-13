import LTF.B.Conditional
import LTF.B.Wire

namespace LTF.B
open X
namespace D
variable {g : List X} {u : Bool}

def initAx (v : Nat) (hv : v ≤ 1) :
    D u g (imp base (imp (lit (emptyAt v)) (member v))) := by
  refine fixed _ _ (single_correct (o := .inst 4 v (.imp (emptyAt 4) (.mem 4 3))) ?_) rfl
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

/-- Pairs of successor variables used by the two registers. -/
def tailAll (y : Nat) := all 5 (imp (lit (succAt y 5)) (member 5))

def stepAx (y : Nat) (hy : y ≤ 1) :
    D u g (imp step (imp (member y) (tailAll y))) := by
  refine fixed _ _ (single_correct (o := .inst 4 y
    (.imp (.mem 4 3) (.all 5 (.imp (succAt 4 5) (.mem 5 3))))) ?_) rfl
  have : y = 0 ∨ y = 1 := by omega
  rcases this with rfl|rfl <;> rfl

def stepAx' (v : Nat) (hv : v ≤ 1) :
    D u g (imp (tailAll (1-v)) (imp (lit (succAt (1-v) v)) (member v))) := by
  refine fixed _ _ (single_correct (o := .inst 5 v
    (.imp (succAt (1-v) 5) (.mem 5 3))) ?_) rfl
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

def initial (v : Nat) (hv : v ≤ 1) :
    D false [] (imp (lit (emptyAt v)) (natAt v)) := by
  refine ded (gen 3 ?_ (ded (ded ?_)))
  · intro b h
    rw [List.mem_singleton] at h
    subst b
    exact emptyAt_free (by omega)
  · exact mp (mp (initAx v hv) (.weak _ .hyp)) (.weak _ (.weak _ .hyp))

def prior (v : Nat) (hv : v ≤ 1) :
    D true g (imp (num v) (natAt v)) :=
  lift (.done ⟨_, .old v hv rfl⟩) _

/-- Consume one register once, giving a proof for the opposite variable
at the next numeral. No numerical existence axiom or induction in TE is used. -/
def advance (v : Nat) (hv : v ≤ 1) :
    D true [] (imp (nxt v) (natAt v)) := by
  have hv' : 1-v ≤ 1 := by omega
  have alt : v = 0 ∨ v = 1 := by omega
  refine ded (gen 3 ?_ (ded (ded (mp (unpack (1-v) ?_ ?_ ?_) (.weak _ (.weak _ .hyp))))))
  · intro b h
    rw [List.mem_singleton] at h
    subst b
    rcases alt with rfl|rfl <;> rfl
  · intro b h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl <;> rcases alt with rfl|rfl <;> rfl
  · rcases alt with rfl|rfl <;> rfl
  · let y := 1-v
    let ctx := [num y, step, base, nxt v]
    let hn : D true ctx (natAt y) := mp (prior y hv') .hyp
    let hm : D true ctx (member y) :=
      mp (mp (mp (ui 3 _ rfl) hn) (.weak _ (.weak _ .hyp))) (.weak _ .hyp)
    let hs : D true ctx (tailAll y) := mp (mp (stepAx y hv') (.weak _ .hyp)) hm
    exact ded (mp (stepAx' v hv) hs)

end D

/-- C's only input. The final line is literally the expanded upper formula. -/
structure CInput (e s : Unary) where
  tape : Tape
  correct : check .zf tape (upper e s) = true

namespace D
variable {e s : Unary}

def denial (s : Unary) := all 0 (imp (num 0) (neg (lit s.body)))

/-- Under the denial of the target, discharge the first of the two
successor graphs. The 0 bound in the consequent shadows the input variable. -/
def first (d : CInput e s) : D true [denial s]
    (imp (nxt 1) (all 0 (imp (lit (succAt 1 0)) (neg (lit e.body))))) := by
  refine unpack 0 ?_ rfl ?_
  · intro a h
    rw [List.mem_singleton] at h
    subst a
    rfl
  · let ctx := [num 0, denial s]
    let c : D true ctx (all 0 (upperBody e s)) := fixed d.tape _ d.correct rfl
    let m : D true ctx (natAt 0) := mp (prior 0 (by decide)) .hyp
    let g : D true ctx (imp (neg (plusTwoNeg e)) (lit s.body)) :=
      mp (mp (ui 0 (upperBody e s) rfl) c) m
    -- H is not rigid. Its instance at its own variable must be generated.
    let ns : D true ctx (neg (lit s.body)) :=
      mp (mp (selfInst 0 _) (.weak _ .hyp)) .hyp
    let p := mp (lift (dne _) ctx) (mt g ns)
    exact ded (mp (ui 1 _ rfl) p)

/-- The second elimination leaves exactly the denial of the single
scheme instance. There is no need to collect its witnesses. -/
def finish (d : CInput e s) : D true [] (imp (two e) (goal s)) := by
  let z := all 0 (imp (ex 1 (nxt 1) (lit (succAt 1 0))) (neg (lit e.body)))
  have genH : ∀ a ∈ [denial s], a.occurs 0 = false := by
    intro a h
    rw [List.mem_singleton] at h
    subst a
    rfl
  have genW : ∀ a ∈ [denial s], a.occurs 1 = false := by
    intro a h
    rw [List.mem_singleton] at h
    subst a
    simp [denial, occurs, s.closed 1 (by decide)]
  let q : D true [denial s] z :=
    gen 0 genH (unpack 1 genW (e.closed 1 (by decide))
      (ded (mp (ui 0 _ rfl) (mp (.weak _ (first d)) .hyp))))
  let p : D true [] (imp (denial s) z) := ded q
  exact ded (mt (.weak _ p) .hyp)
end D

/-- Seal the checked programs so conversion does not normalise a
multi-thousand-line Hilbert derivation during an index comparison. -/
opaque initBlock (v : Nat) (h : v ≤ 1) :
    Block false (imp (lit (emptyAt v)) (natAt v)) := (D.initial v h).block
opaque stepBlock (v : Nat) (h : v ≤ 1) :
    Block true (imp (nxt v) (natAt v)) := (D.advance v h).block
def endBlock {e s : Unary} (c : CInput e s) :
    Block true (imp (two e) (goal s)) :=
  ⟨.mp (all 0 (upperBody e s)) (imp (two e) (goal s)) (condBlock e s).plan (.const c.tape),
    .mp (condBlock e s).typed (.const c.correct rfl)⟩

def start (v : Nat) (h : v ≤ 1) := (initBlock v h).plan.run 0 ⟨[],[]⟩
def transition (k : Nat) (r : Reg) (v : Nat) (h : v ≤ 1) :=
   (stepBlock v h).plan.run k r

def registers : Nat → Reg
  | 0 => ⟨start 0 (by decide), start 1 (by decide)⟩
  | k+1 => ⟨transition k (registers k) 0 (by decide),
      transition k (registers k) 1 (by decide)⟩

theorem reg_get_zero (v : Nat) (h : v ≤ 1) :
    (registers 0).get v = start v h := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem reg_get_succ (k v : Nat) (h : v ≤ 1) :
    (registers (k+1)).get v = transition k (registers k) v h := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem inv_all (k : Nat) : Inv k (registers k) := by
  induction k with
  | zero =>
    intro v h
    rw [reg_get_zero v h]
    exact (initBlock v h).typed.correct 0 ⟨[],[]⟩ (by simp)
  | succ k ih =>
    intro v h
    rw [reg_get_succ k v h]
    have q := (stepBlock v h).typed.correct k (registers k) (fun _ => ih)
    rw [eval, eval_nxt, eval_nat] at q
    exact q

variable {e s : Unary}

def reduction (c : CInput e s) (k : Nat) : Tape :=
  (endBlock c).plan.run k (registers k)

theorem reduction_correct (c : CInput e s) (k : Nat) :
    check .zf (reduction c k) (Fm.imp (instanceAt e (k+2)) (instanceAt s k)) = true :=
  (endBlock c).typed.correct k (registers k) (fun _ => inv_all k)

def onlyAxiom (e : Unary) (k : Nat) := single (.scheme (k+2)) (instanceAt e (k+2))

def generate (c : CInput e s) (k : Nat) : Tape :=
  applyMP (reduction c k) (onlyAxiom e k) (instanceAt e (k+2)) (instanceAt s k)

theorem generate_correct (c : CInput e s) (k : Nat) :
    check (.te e) (generate c k) (instanceAt s k) = true :=
  applyMP_correct (lift_check e (reduction_correct c k)) (scheme_two e k)

/-- Inspect all scheme annotations, including any in the supplied proof. -/
def uses : Tape → List Nat
  | [] => []
  | ⟨_,.ax (.scheme m)⟩ :: p => m :: uses p
  | _ :: p => uses p

theorem pure_uses {p : Tape} (h : scan .zf p = true) : uses p = [] := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    rw [scan, Bool.and_eq_true] at h
    have e := ih h.1
    have h' := h.2
    rcases l with ⟨a,r⟩
    cases r with
    | ax o => cases o <;> first | exact e | simp [Line.ok, Origin.read] at h'
    | _ => exact e

theorem generate_uses (c : CInput e s) (k : Nat) :
    uses (generate c k) = [k+2] :=
  congrArg (List.cons (k+2)) (pure_uses (check_iff.mp (reduction_correct c k)).1)

/-- Nat API. Evaluating the tree before encoding avoids enormous intermediate
natural numbers. The encoded result is for proofs and external interfaces. -/
def d (c : CInput e s) (k : Nat) := tapeCode (generate c k)

theorem generator_nat (c : CInput e s) (k : Nat) :
    Prf (.te e) (d c k) (instanceAt s k).code = true := by
  rw [d, Prf_code]
  exact generate_correct c k

end LTF.B

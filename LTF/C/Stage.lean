import LTF.C.Backwards
import LTF.C.Diagonal
import LTF.C.Return

/-! The intermediate graph statement for the direct route from the
concrete witness to the concrete period formula. The input records
local segment conditions. The output forgets all embeddings, segments,
critical points and rank stages. Only multiplication, ordinal heights,
the two power graphs and their consequences remain. -/
namespace LTF.C.Hilbert.Stage
open Formula
open Descent (edge A H I R)
open Right (P U L)
open Orbit (Q)
open Statement (inductiveAtZero outputStep specializes backwards contract)

def g := 50
def carrier := 56
def table := 57
def elt (x : Nat) := mem x carrier
def mul (x y z : Nat) := ex 19 (conj (edge table x 19) (edge 19 y z))

/-- The graph stores rows indexed by carrier elements. -/
def total := all 41 (all 42 (imp (conj (elt 41) (elt 42))
  (ex 43 (conj (elt 43) (conj (mul 41 42 43)
    (all 44 (imp (mul 41 42 44) (eq 43 44))))))))
def units := all 41 (imp (elt 41) (conj (mul I 41 41) (mul 41 I I)))
def triangle := conj (mul 41 42 44) (conj (mul 41 43 45) (mul 42 43 46))
def ld := all 41 (all 42 (all 43 (imp (conj (elt 41) (conj (elt 42) (elt 43)))
  (all 44 (all 45 (all 46 (imp triangle
    (all 47 (imp (mul 41 46 47) (mul 44 45 47))))))))))
def covered := all 41 (imp (elt 41) (ex 0 (conj (mem 0 A) (edge H 41 0))))
def algebra := conj (conj (elt I) (elt g)) (conj total (conj units (conj ld covered)))

def column (y : Nat) := all 42 (imp (elt 42)
  (all 43 (iff (edge R 42 43) (mul 42 y 43))))
def row := all 42 (all 43 (imp (edge L 42 43)
  (conj (elt 42) (mul g 42 43))))
def origin := all 4 (imp (vacuous 4)
  (conj (edge Q 4 g) (conj (all 15 (imp (edge Q 4 15) (eq 15 g)))
    (all 15 (imp (edge P 4 15) (eq 15 g))))))
def links := conj (column g) (conj row origin)

def allColumns (φ : Formula) :=
  all 41 (imp (elt 41) (ex R (ex Height.segments (conj (column 41) φ))))
def localData := conj Height.presentations Height.interpolation

def leftData := conj (transitive A) Orbit.graphLaws
def bare := conj algebra (conj links (conj leftData Right.powers))
def endpoints := ex 15 (ex 16 (Right.entries 0 15 16))
def criticalData := conj Right.diagonalFree (conj Right.start
  (conj Right.below (conj Right.points (conj Diagonal.localLaws endpoints))))

/-- No return index or nonunit hypothesis occurs in these data. -/
def initial := conj inductiveAtZero (conj bare (conj localData
  (conj (allColumns localData) criticalData)))

def nonzero := ex 15 (conj (edge P 0 15) (neg (eq 15 I)))
def finiteData := conj inductiveAtZero (conj bare (conj (allColumns Descent.drop)
  (conj Orbit.naturalReturn nonzero)))

variable {p q : Formula}

/-- Monotonicity of the existential in the five-letter Hilbert basis. -/
def liftEx (v : Nat) (d : Tree (imp p q)) : Tree (imp (ex v p) (ex v q)) := by
  have n : Seq [p,all v (neg q)] (neg q) :=
    (Seq.top (Γ:=[]) (p:=all v (neg q))).spec.weak
  have m : Seq [all v (neg q)] (neg p) :=
    Seq.deny ((Seq.mp.liftTree d).mp Seq.top) n
  have u := Seq.gen v m (by simp [Fresh,occurs])
  have w : Seq [ex v p] (ex v q) :=
    Seq.deny (u.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact w.intro.proof

def allDrops : Tree (imp (allColumns localData) (allColumns Descent.drop)) := by
  let r := imp Height.presentations (imp Height.interpolation Descent.drop)
  have h : Seq [conj (column 41) localData] (conj (column 41) localData) := Seq.top
  have l := Tree.omitBind r r.bound Height.fromInterpolation
  have f := Seq.pair h.first (((Seq.mp.liftTree l).mp h.second.first).mp h.second.second)
  have a := liftEx R (liftEx Height.segments f.intro.proof)
  have w : Seq [allColumns localData] (allColumns localData) := Seq.top
  exact (Seq.gen 41 (Seq.intro ((Seq.mp.liftTree a).mp (w.spec.weak.mp Seq.top)))
    (by simp [Fresh,allColumns,occurs])).intro.proof

private theorem fresh {n : Nat} {Γ : List Formula}
    (b : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp b r hr

private def power :
    Tree (imp criticalData (imp Right.powers (imp inductiveAtZero nonzero))) := by
  let Γ := [inductiveAtZero,Right.powers,criticalData]
  have h : Seq Γ criticalData := Seq.top.weak.weak
  have t := h.second.second.second
  have u := (Seq.mp.liftTree Diagonal.transfer).mp t.second.first
  have k : Seq Γ Right.laws :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first
      (Seq.pair Seq.top.weak (Seq.pair t.first u))))
  have d := ((Seq.mp.liftTree Right.survive).mp k).spec.mp
    (Seq.top : Seq Γ inductiveAtZero)
  have ans : Seq Γ nonzero := by
    apply Seq.obtainEx t.second.second _ (fresh (by decide)) (by decide)
    have a : Seq (ex 16 (Right.entries 0 15 16)::Γ) (ex 16 (Right.entries 0 15 16)) :=
      Seq.top
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    exact Seq.witness 15 (Seq.pair Seq.top.first
      (d.spec.spec.weak.weak.mp Seq.top).second)
  exact ans.intro.intro.intro.proof

/-- The open proof keeps the actual powers, unit, heights, and graph
of multiplication fixed through all three steps. -/
def reduce : Tree (imp initial finiteData) := by
  have h : Seq [initial] initial := Seq.top
  have b := h.second.first
  have t := h.second.second
  have orbit : Seq [initial] Orbit.laws := Seq.pair t.first b.second.second.first
  have first := (Seq.mp.liftTree Orbit.deriveNatural).mp orbit
  have live := (((Seq.mp.liftTree power).mp t.second.second).mp b.second.second.second).mp h.first
  have drop := (Seq.mp.liftTree allDrops).mp t.second.first
  exact (Seq.pair h.first (Seq.pair b (Seq.pair drop (Seq.pair first live)))).intro.proof

def bind (q : Formula) : Nat → Formula
  | 0 => q
  | k+1 => ex (k+1) (bind q k)

def liftBind (d : Tree (imp p q)) (n : Nat) :
    Tree (imp (bind p n) (bind q n)) := by
  induction n with
  | zero => exact d
  | succ i ih => exact liftEx (i+1) ih

def input := bind initial 58
def output := bind finiteData 58

theorem free (r : Formula) (n v : Nat) (h : v ≠ 0) :
    (bind r n).occurs v = (decide (n < v) && r.occurs v) := by
  induction n with
  | zero => simp [bind,Nat.pos_of_ne_zero h]
  | succ i ih =>
    by_cases k : v = i+1
    · simp [bind,ex,occurs,k]
    · have l : i+1 < v ↔ i < v := by omega
      simp [bind,ex,occurs,ih,k,l]

theorem input_free (v : Nat) (h : v ≠ 0) : input.occurs v = false := by
  rw [input,free initial _ _ h]
  by_cases a : 58 < v
  · have b : initial.bound ≤ 59 := by decide
    rw [initial.above (by omega),Bool.and_false]
  simp [a]

theorem goal_free (v : Nat) (h : v ≠ 0) : (backwards input).occurs v = false := by
  have u := input_free v h
  simp [backwards,Statement.lower,inductiveAtZero,Statement.successor,
    Formula.iff,conj,occurs,h,u,bne]
  <;> grind (splits := 22)

def forget : Tree (imp input output) := liftBind reduce 58

/-- The first premise is the geometric construction at the last two
predecessors. The second is the algebraic and arithmetic readout. -/
def combine {E S : Formula} (e : E.occurs 1 = false) (s : S.occurs 1 = false) :
    Tree (imp (specializes E (backwards input))
      (imp (outputStep output S) (contract E S))) := by
  let r := specializes E (backwards input)
  let Γ := [outputStep output S,r]
  have a : Seq Γ r := Seq.top.weak
  have b : Seq Γ (outputStep output S) := Seq.top
  have g : Fresh 0 Γ := by simp [Fresh,Γ,r,outputStep,specializes,occurs]
  have c : Seq Γ (outputStep input S) := by
    apply Seq.gen 0 _ g
    apply Seq.intro
    apply Seq.intro
    exact (b.spec.weak.mp Seq.top).weak.mp ((Seq.mp.liftTree forget).mp Seq.top)
  have d := Statement.reverseTwo e (input_free 1 (by decide)) s
  exact (((Seq.mp.liftTree d).mp a).mp c).intro.intro.proof

end LTF.C.Hilbert.Stage

import LTF.UG1.FixedCore

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384

variable {Γ : List Formula} {xs : List Nat} {i j : Nat}

def typed (d : Seq Γ fixed) (u : idx i ∈ names) : Seq Γ (mem (idx i) 6) :=
  choose _ _ d.first.first (List.mem_map.mpr ⟨idx i,u,rfl⟩)

def lookup {s : Nat} (d : Seq Γ (coordinates xs s)) (u : i ∈ xs) : Seq Γ (query s (idx i) i) :=
  choose _ _ d (List.mem_map.mpr ⟨i,u,rfl⟩)

def compareAt (e : Bool) (a b : Nat) := if e then eq a b else mem a b
def opcode (e : Bool) (a b : Nat) : Limit.Op := if e then eqAtom a b else Limit.atom a b
private def pair (e : Bool) := conj (query 10 56 45) (conj (query 10 57 46) (compareAt e 45 46))
private def onPair (e : Bool) (a b x y : Nat) :=
  imp (conj (mem a 6) (mem b 6)) (imp (Coordinate.total 10 6)
    (imp (conj (query 10 a x) (query 10 b y))
      (iff (opcode e a b 3 8 10) (compareAt e x y))))
private def pairRule (e : Bool) := all 56 (all 57 (all 58 (all 59 (onPair e 56 57 58 59))))

private def decode (e : Bool) : Tree (pairRule e) := by
  let i := conj (mem 56 6) (mem 57 6)
  let k := conj (query 10 56 58) (query 10 57 59)
  let Δ := [k,Coordinate.total 10 6,i]
  have h : Seq Δ k := Seq.top
  have m : Seq Δ i := Seq.top.weak.weak
  have u : Seq Δ (imp (Coordinate.total 10 6) (Coordinate.single 10 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 10 (by decide +kernel)).inst 6 (by decide +kernel)
  have a : Seq Δ (imp (mem 56 6) (Coordinate.singleAt 10 56)) :=
    (u.mp Seq.top.weak).inst 56 (by decide +kernel)
  have b : Seq Δ (imp (mem 57 6) (Coordinate.singleAt 10 57)) :=
    (u.mp Seq.top.weak).inst 57 (by decide +kernel)
  have x : Seq Δ (imp (query 10 56 45) (imp (query 10 56 58) (eq 45 58))) :=
    ((a.mp m.first).inst 45 (by decide +kernel)).inst 58 (by decide +kernel)
  have y : Seq Δ (imp (query 10 57 46) (imp (query 10 57 59) (eq 46 59))) :=
    ((b.mp m.second).inst 46 (by decide +kernel)).inst 59 (by decide +kernel)
  let test := ex 45 (ex 46 (pair e))
  have l : Seq Δ (imp test (compareAt e 58 59)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by cases e <;> decide +kernel)) (by cases e <;> decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by cases e <;> decide +kernel)) (by cases e <;> decide +kernel)
    let Θ := pair e::ex 46 (pair e)::test::Δ
    have d : Seq Θ (pair e) := Seq.top
    have f := (x.weak.weak.weak.mp d.first).mp h.first.weak.weak.weak
    have g := (y.weak.weak.weak.mp d.second.first).mp h.second.weak.weak.weak
    cases e <;> exact eqMove g (eqMove f d.second.second rfl) rfl
  have r : Seq Δ (imp (compareAt e 58 59) test) := by
    apply Seq.intro
    cases e <;> exact witnessAt 58 (witnessAt 59
      (Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)) (by decide +kernel)) (by decide +kernel)
  have z : Seq [] (onPair e 56 57 58 59) := by
    cases e <;> exact (Seq.pair l r).intro.intro.intro
  exact Tree.generalize 56 (Tree.generalize 57 (Tree.generalize 58 (Tree.generalize 59 z.proof)))

private def spec4 (t : Formula) (a b x y : Nat) :=
  let l := t.change 56 a
  let m := l.change 57 b
  let n := m.change 58 x
  (all 57 (all 58 (all 59 t))).allowed 56 a && (all 58 (all 59 l)).allowed 57 b &&
  (all 59 m).allowed 58 x && n.allowed 59 y
private def at4 (t : Formula) (a b x y : Nat) :=
  (((t.change 56 a).change 57 b).change 58 x).change 59 y

private def specPair (e : Bool) (i j : Nat) :=
  let d := onPair e 56 57 58 59
  spec4 d (idx i) (idx j) i j &&
    decide (at4 d (idx i) (idx j) i j = onPair e (idx i) (idx j) i j)

private def applyPair (e : Bool) (u : specPair e i j = true) :
    Tree (onPair e (idx i) (idx j) i j) := by
  simp only [specPair,spec4,Bool.and_eq_true,decide_eq_true_eq] at u
  have t : Seq [] (pairRule e) := ⟨decode e⟩
  have z := (((t.inst (idx i) u.1.1.1.1).inst (idx j) u.1.1.1.2).inst i u.1.1.2).inst j u.1.2
  rw [← u.2]
  exact z.proof

private def build (e : Bool) (a b : Nat) := imp (conj (mem a 6) (mem b 6))
  (ex 53 (node 53 (opcode e a b)))
private def buildOK (e : Bool) (i j : Nat) :=
  let d := build e 51 52
  (all 52 d).allowed 51 (idx i) && (d.change 51 (idx i)).allowed 52 (idx j) &&
    decide ((d.change 51 (idx i)).change 52 (idx j) = build e (idx i) (idx j))
private def generate (e : Bool) (d : Seq Γ fixed) (u : buildOK e i j = true) :
    Seq Γ (build e (idx i) (idx j)) := by
  have v : Seq Γ (all 51 (all 52 (build e 51 52))) := by
    cases e
    · exact d.second.second.first
    · exact d.second.first
  simp only [buildOK,Bool.and_eq_true,decide_eq_true_eq] at u
  rw [← u.2]
  exact (v.inst (idx i) u.1.1).inst (idx j) u.1.2

private def atAtom (e : Bool) (i j : Nat) := [node 53 (opcode e (idx i) (idx j)),fixed]

def atomOK (xs : List Nat) (e : Bool) (i j : Nat) :=
  decide (i ∈ xs) && decide (j ∈ xs) && decide (idx i ∈ names) && decide (idx j ∈ names) &&
  specPair e i j && buildOK e i j && clear (10::xs) (atAtom e i j)

private def atomLaw (e : Bool) (v t : Nat) (h : atomOK xs e i j = true)
    (a : Seq (atAtom e i j) (law v t 53 (opcode e (idx i) (idx j)))) :
    Seq (atAtom e i j) (all 10 (meaning xs (compareAt e i j) v t 53 10)) := by
  simp only [atomOK,Bool.and_eq_true,decide_eq_true_eq] at h
  let Δ := row xs v 10::atAtom e i j
  have d : Seq Δ fixed := Seq.top.weak.weak
  have b : Seq Δ (row xs v 10) := Seq.top
  have x := typed (i := i) d h.1.1.1.1.2
  have y := typed (i := j) d h.1.1.1.2
  have z := Seq.pair (lookup b.second h.1.1.1.1.1.1) (lookup b.second h.1.1.1.1.1.2)
  have k := (((Seq.mp.liftTree (applyPair e h.1.1.2)).mp (Seq.pair x y)).mp b.first.first.second).mp z
  have m := a.spec.weak.mp b.first
  have l : Seq Δ (iff (query t 53 10) (Rel (compareAt e i j) v)) := by
    cases e <;> exact Seq.pair (Seq.intro (k.first.weak.mp (m.first.weak.mp Seq.top)))
      (Seq.intro (m.second.weak.mp (k.second.weak.mp Seq.top)))
  exact close l.intro (10::xs) h.2

def atomic (e : Bool) (h : atomOK xs e i j = true) : Code xs (compareAt e i j) := by
  have a : Seq [fixed] fixed := Seq.top
  have u := h
  simp only [atomOK,Bool.and_eq_true,decide_eq_true_eq] at u
  have x := typed (i := i) a u.1.1.1.1.2
  have y := typed (i := j) a u.1.1.1.2
  have k := (generate e a u.1.2).mp (Seq.pair x y)
  have t : Seq (atAtom e i j) (node 53 (opcode e (idx i) (idx j))) := Seq.top
  have z := Seq.witness 53 (Seq.pair t.first (Seq.pair (atomLaw e 3 8 h t.second.first)
    (atomLaw e 4 9 h t.second.second)))
  have v : Seq [fixed] (ex 53 (coded xs (compareAt e i j) 53)) :=
    Seq.obtainEx k z (fresh (by decide +kernel)) (by simp [ex,occurs])
  exact v.intro.proof

end LTF.UG1.Fixed

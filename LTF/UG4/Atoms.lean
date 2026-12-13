import LTF.UG4.Representation

namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def tagNum (b : Bool) := if b then 1 else 0
def rel (b : Bool) (x y : Nat) := if b then mem x y else eq x y
def seen (i j x y : Nat) := conj (query 10 i x) (query 10 j y)
def readCtx := [seen 30 32 63 64,vars,g]
def contentAt (b : Bool) (x y : Nat) :=
  conj (query 10 30 x) (conj (query 10 32 y) (rel b x y))

private def decode (b : Bool) :
    Seq readCtx (iff (atom (rel b) 10) (rel b 63 64)) := by
  have h : Seq readCtx (seen 30 32 63 64) := Seq.top
  have i : Seq readCtx vars := Seq.top.weak
  have d : Seq readCtx g := Seq.top.weak.weak
  have k : Seq readCtx (imp (Coordinate.total 10 6) (Coordinate.single 10 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 10 (by decide)).inst 6 (by decide)
  have u := k.mp d.second.first.first.second
  have a : Seq readCtx (imp (mem 30 6) (Coordinate.singleAt 10 30)) := u.inst 30 (by decide)
  have t : Seq readCtx (imp (mem 32 6) (Coordinate.singleAt 10 32)) := u.inst 32 (by decide)
  have x : Seq readCtx (imp (query 10 30 45) (imp (query 10 30 63) (eq 45 63))) :=
    ((a.mp i.first).inst 45 (by decide)).inst 63 (by decide)
  have y : Seq readCtx (imp (query 10 32 46) (imp (query 10 32 64) (eq 46 64))) :=
    ((t.mp i.second).inst 46 (by decide)).inst 64 (by decide)
  have f : Seq readCtx (imp (atom (rel b) 10) (rel b 63 64)) := by
    let Δ := contentAt b 45 46 :: ex 46 (contentAt b 45 46) :: atom (rel b) 10 :: readCtx
    have v : Seq Δ (contentAt b 45 46) := Seq.top
    have e := (x.weak.weak.weak.mp v.first).mp h.first.weak.weak.weak
    have s := (y.weak.weak.weak.mp v.second.first).mp h.second.weak.weak.weak
    have m : Seq Δ (rel b 63 46) := by cases b <;> exact eqMove e v.second.second rfl
    have n : Seq Δ (rel b 63 64) := by cases b <;> exact eqMove s m rfl
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (clearSlots (by cases b <;> decide +kernel)) (by cases b <;> decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by cases b <;> decide +kernel)) (by cases b <;> decide)
    exact n
  have r : Seq readCtx (imp (rel b 63 64) (atom (rel b) 10)) := by
    apply Seq.intro
    let Δ := rel b 63 64 :: readCtx
    have v : Seq Δ (contentAt b 63 64) := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    have w : Seq Δ (ex 46 (contentAt b 63 46)) := by
      apply Seq.deny v.weak
      have n : Seq (all 46 (neg (contentAt b 63 46))::Δ) (all 46 (neg (contentAt b 63 46))) :=
        Seq.top
      cases b <;> exact n.inst 64 (by decide)
    apply Seq.deny w.weak
    have n : Seq (all 45 (neg (ex 46 (contentAt b 45 46)))::Δ)
      (all 45 (neg (ex 46 (contentAt b 45 46)))) := Seq.top
    cases b <;> exact n.inst 63 (by decide)
  exact Seq.pair f r

def atomic (b : Bool) (i j x y : Nat) :=
  imp syntaxData (imp (conj (mem i 6) (mem j 6))
    (imp (binary (tagNum b) i j 33)
      (conj (mem 33 7) (imp g (imp (seen i j x y) (iff (query 51 33 10) (rel b x y)))))))

def readAtom (b : Bool) : Tree (all 30 (all 32 (all 63 (all 64 (atomic b 30 32 63 64))))) := by
  let Γ := [tag (tagNum b),vars,syntaxData]
  have l : Seq Γ syntaxData := Seq.top.weak.weak
  have m : Seq Γ vars := Seq.top.weak
  have h : Seq Γ (tag (tagNum b)) := Seq.top
  have a : Seq Γ (imp (neg (tag 0)) (tag 1)) := by
    cases b
    · exact Seq.intro (Seq.boom h.weak Seq.top)
    · exact Seq.intro h.weak
  have u := l.first.spec.spec.spec.mp (Seq.pair m.first (Seq.pair m.second a))
  have n : Seq (g::Γ) g := Seq.top
  have z : Seq (g::Γ) (iff (query 51 33 10) (atom (rel b) 10)) := by
    have r : Seq Γ (arg (tagNum b)) := Seq.pair m.first (Seq.pair m.second h)
    cases b
    · exact (lawsHere n).first.spec.spec.spec.mp r.weak
    · exact (lawsHere n).second.first.spec.spec.spec.mp r.weak
  have v := ((Seq.mp.liftTree (decode b).intro.intro.intro.proof).mp n).mp m.weak
  have t := Seq.intro (link z.weak (v.weak.mp Seq.top))
  exact .generalize 30 (.generalize 32 (.generalize 63 (.generalize 64
    (Seq.pair u t.intro).intro.intro.intro.proof)))

def number20 : Seq [basis] (mem 20 6) := Seq.top.first.second.second.first
def number21 : Seq [basis] (mem 21 6) := Seq.top.first.second.second.second
def number23 : Seq [basis] (mem 23 6) := by
  have h : Seq [basis] (succAt 23 6) := Seq.top.first.second.first
  have u : Seq [basis] (iff (mem 23 6) (imp (neg (mem 23 23)) (eq 23 23))) :=
    h.inst 23 (by decide)
  exact u.second.mp (Seq.intro (Seq.ax (.refl 23)))

private def finishAtom {i j x y : Nat} {b : Bool}
    (a : Tree (atomic b i j x y)) (t : Tree (ex 33 (binary (tagNum b) i j 33)))
    (l : Seq [basis] (mem i 6)) (r : Seq [basis] (mem j 6))
    (n : Seq [g] (seen i j x y))
    (f : available [binary (tagNum b) i j 33,basis] = true := by decide +kernel)
    (k : fits 33 (rel b x y) = true := by decide +kernel)
    (e : (ex 22 (token 22 (rel b x y))).occurs 33 = false := by decide +kernel) :
    Rep (rel b x y) := by
  have h : Seq [basis] syntaxData := Seq.top.second
  have p := ((Seq.mp.liftTree a).mp h).mp (Seq.pair l r)
  let Γ := [binary (tagNum b) i j 33,basis]
  have z := p.weak.mp (Seq.top : Seq Γ (binary (tagNum b) i j 33))
  have v : Seq (g::Γ) (seen i j x y) := (Seq.mp.liftTree n.intro.proof).mp Seq.top
  have w := sealEvaluation f ((z.second.weak.mp Seq.top).mp v)
  have d := close k (Seq.pair z.first w)
  exact (Seq.obtainEx (Seq.mp.liftTree t) d (clearSlots (by decide)) e).intro.proof

def mem6061 : Rep (mem 60 61) := by
  have a : Seq [] (atomic true 20 21 60 61) :=
    ((((Seq.mp.liftTree (readAtom true)).inst 20 (by decide +kernel)).inst 21
      (by decide +kernel)).inst 60 (by decide +kernel)).inst 61 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 1 20 21 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 1)))).inst 20
      (by decide)).inst 21 (by decide)
  have n : Seq [g] (seen 20 21 60 61) := Seq.pair Seq.top.second.second.first Seq.top.second.second.second.first
  exact finishAtom (b := true) a.proof t.proof number20 number21 n

def mem6261 : Rep (mem 62 61) := by
  have a : Seq [] (atomic true 23 21 62 61) :=
    ((((Seq.mp.liftTree (readAtom true)).inst 23 (by decide +kernel)).inst 21
      (by decide +kernel)).inst 62 (by decide +kernel)).inst 61 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 1 23 21 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 1)))).inst 23
      (by decide)).inst 21 (by decide)
  have n : Seq [g] (seen 23 21 62 61) := Seq.pair Seq.top.second.second.second.second Seq.top.second.second.second.first
  exact finishAtom (b := true) a.proof t.proof number23 number21 n

def mem6162 : Rep (mem 61 62) := by
  have a : Seq [] (atomic true 21 23 61 62) :=
    ((((Seq.mp.liftTree (readAtom true)).inst 21 (by decide +kernel)).inst 23
      (by decide +kernel)).inst 61 (by decide +kernel)).inst 62 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 1 21 23 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 1)))).inst 21
      (by decide)).inst 23 (by decide)
  have n : Seq [g] (seen 21 23 61 62) := Seq.pair Seq.top.second.second.second.first Seq.top.second.second.second.second
  exact finishAtom (b := true) a.proof t.proof number21 number23 n

def mem6160 : Rep (mem 61 60) := by
  have a : Seq [] (atomic true 21 20 61 60) :=
    ((((Seq.mp.liftTree (readAtom true)).inst 21 (by decide +kernel)).inst 20
      (by decide +kernel)).inst 61 (by decide +kernel)).inst 60 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 1 21 20 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 1)))).inst 21
      (by decide)).inst 20 (by decide)
  have n : Seq [g] (seen 21 20 61 60) := Seq.pair Seq.top.second.second.second.first Seq.top.second.second.first
  exact finishAtom (b := true) a.proof t.proof number21 number20 n

def mem6260 : Rep (mem 62 60) := by
  have a : Seq [] (atomic true 23 20 62 60) :=
    ((((Seq.mp.liftTree (readAtom true)).inst 23 (by decide +kernel)).inst 20
      (by decide +kernel)).inst 62 (by decide +kernel)).inst 60 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 1 23 20 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 1)))).inst 23
      (by decide)).inst 20 (by decide)
  have n : Seq [g] (seen 23 20 62 60) := Seq.pair Seq.top.second.second.second.second Seq.top.second.second.first
  exact finishAtom (b := true) a.proof t.proof number23 number20 n

def eq6260 : Rep (eq 62 60) := by
  have a : Seq [] (atomic false 23 20 62 60) :=
    ((((Seq.mp.liftTree (readAtom false)).inst 23 (by decide +kernel)).inst 20
      (by decide +kernel)).inst 62 (by decide +kernel)).inst 60 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 0 23 20 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 0)))).inst 23
      (by decide)).inst 20 (by decide)
  have n : Seq [g] (seen 23 20 62 60) := Seq.pair Seq.top.second.second.second.second Seq.top.second.second.first
  exact finishAtom (b := false) a.proof t.proof number23 number20 n

def eq6062 : Rep (eq 60 62) := by
  have a : Seq [] (atomic false 20 23 60 62) :=
    ((((Seq.mp.liftTree (readAtom false)).inst 20 (by decide +kernel)).inst 23
      (by decide +kernel)).inst 60 (by decide +kernel)).inst 62 (by decide +kernel)
  have t : Seq [] (ex 33 (binary 0 20 23 33)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 32 (code 0)))).inst 20
      (by decide)).inst 23 (by decide)
  have n : Seq [g] (seen 20 23 60 62) := Seq.pair Seq.top.second.second.first Seq.top.second.second.second.second
  exact finishAtom (b := false) a.proof t.proof number20 number23 n

end LTF.UG4.Transfer.Syntax

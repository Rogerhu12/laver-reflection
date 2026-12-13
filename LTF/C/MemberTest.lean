import LTF.C.AtomicClause
import LTF.C.Tuple
import LTF.C.Growth

/-! A concrete instance of elementarity. Two graphs of assignments on
the same internal ordinal two witness preservation and reflection of
membership for arbitrary values occurring in the embedding graph. -/
namespace LTF.C.Hilbert.MemberTest
open Formula EntryCanon Coordinate AtomicClause OpenB LTF
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def result := iff (mem 31 32) (mem 41 42)
def two := conj (mem 20 6) (conj (mem 21 6)
  (conj (neg (eq 20 21)) (Restriction.unordered 6 20 21 35)))
def record := conj (Statement.inductiveAtZero.change 0 6) (conj two secondTag)
def tuple := conj (maps 10 6 3) (name 10 31 32)
def base := conj (maps 5 3 4) (conj graphs inDomain)
def indices := conj index secondTag

private def slots : Tree (ex 20 (ex 21 (ex 6 (ex 22 record)))) := by
  have h : Seq [] (ex 20 (ex 21 (ex 23 (ex 22 SlotPair.data)))) := ⟨SlotPair.construct⟩
  exact (Alpha.convert h (q := ex 20 (ex 21 (ex 6 (ex 22 record)))) (by decide)).proof

private def assignment : Tree (imp two (imp inDomain (ex 10 tuple))) := by
  have h : Seq [] (all 23 (all 33 (imp SlotPair.two
      (imp (conj (mem 31 33) (mem 32 33))
        (ex 27 (conj (Tuple.maps 27 23 33) (Tuple.named 27 31 32))))))) :=
    ⟨Tree.generalize 23 (Tree.generalize 33 Tuple.construct)⟩
  have u : Seq [] (imp two (imp inDomain
      (ex 27 (conj (maps 27 6 3) (name 27 31 32))))) :=
    (h.inst 6 (by decide)).inst 3 (by decide)
  have v : Seq [inDomain,two] (ex 10 tuple) :=
    Alpha.convert ((u.weak.weak.mp Seq.top.weak).mp Seq.top) (by decide)
  exact v.intro.intro.proof

private def domain : Tree (imp (maps 5 3 4) (imp graphs base)) := by
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  let Γ := [graphs,maps 5 3 4]
  have d : Seq Γ (all 31 (all 32 (imp (maps 5 3 4)
      (imp (query 5 31 32) (mem 31 3))))) :=
    (((Seq.mp.liftTree t).inst 5 (by decide)).inst 3 (by decide)).inst 4 (by decide)
  have m : Seq Γ (maps 5 3 4) := Seq.top.weak
  have g : Seq Γ graphs := Seq.top
  have x : Seq Γ (imp (maps 5 3 4) (imp (query 5 31 41) (mem 31 3))) :=
    d.spec.inst 41 (by decide)
  have y : Seq Γ (imp (maps 5 3 4) (imp (query 5 32 42) (mem 32 3))) := by
    have f : Seq Γ (all 31 (all 40 (imp (maps 5 3 4)
        (imp (query 5 31 40) (mem 31 3))))) := Alpha.convert d (by decide)
    exact (f.inst 32 (by decide)).inst 42 (by decide)
  have i : Seq Γ inDomain := Seq.pair ((x.mp m).mp g.first) ((y.mp m).mp g.second)
  exact (Seq.pair m (Seq.pair g i)).intro.intro.proof

private def chain {Γ : List Formula} {p q r : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def ctx := [comparison,evidence,tuple,indices,base]

private def atomic : Seq ctx result := by
  have w : Seq ctx comparison := Seq.top
  have e : Seq ctx evidence := Seq.top.weak
  have s : Seq ctx tuple := Seq.top.weak.weak
  have i : Seq ctx indices := Seq.top.weak.weak.weak
  have b : Seq ctx base := Seq.top.weak.weak.weak.weak
  have u : Seq ctx (name 11 41 42) := (((((((Seq.mp.liftTree move).mp s.first.first.second).mp
    b.first.first.second).mp w.second.first).mp i.first).mp b.second.second).mp s.second).mp b.second.first
  have g : Seq ctx guard := Seq.pair i.first.first (Seq.pair i.first.second i.second)
  have p := e.first.spec.spec.spec.mp (Seq.pair i.first.first
    (Seq.pair i.first.second (Seq.intro i.second.weak)))
  have a := w.second.second.spec.mp p
  have f := (e.second.first.spec.mp s.first).spec.spec.spec.mp g
  have t : Seq ctx (imp (maps 11 6 4) (rule 11 9)) :=
    e.second.second.first.inst 11 (by decide)
  have h := (t.mp w.first).spec.spec.spec.mp g
  have l : Seq ctx (imp index (imp (total 10 6) (imp (name 10 31 32)
      (iff (value 10) (mem 31 32))))) :=
    (((Seq.mp.liftTree Coordinate.read).inst 10 (by decide)).inst 31 (by decide)).inst 32 (by decide)
  have r : Seq ctx (imp index (imp (total 11 6) (imp (name 11 41 42)
      (iff (value 11) (mem 41 42))))) :=
    (((Seq.mp.liftTree Coordinate.read).inst 11 (by decide)).inst 41 (by decide)).inst 42 (by decide)
  have left := chain f (((l.mp i.first).mp s.first.first.second).mp s.second)
  have right := chain h (((r.mp i.first).mp w.first.first.second).mp u)
  exact chain (Seq.pair left.second left.first) (chain a right)

private def side : Seq [evidence,tuple,indices,base] result := by
  let Γ := [evidence,tuple,indices,base]
  have e : Seq Γ evidence := Seq.top
  have s : Seq Γ tuple := Seq.top.weak
  have w := e.second.second.second.spec.mp s.first
  exact (Height.unpack [11] atomic (by decide)).intro.mp w

private def inside : Seq [record,projected,base] result := by
  let Γ := [record,projected,base]
  have r : Seq Γ record := Seq.top
  have p : Seq Γ projected := Seq.top.weak
  have b : Seq Γ base := Seq.top.weak.weak
  have i : Seq Γ indices := Seq.pair (Seq.pair r.second.first.first r.second.first.second.first)
    r.second.second
  have v := p.second.spec.mp r.first
  have t := ((Seq.mp.liftTree assignment).mp r.second.first).mp b.second.second
  have h := Height.unpack [7,8,9] side (by decide)
  have k := Height.unpack [10] h.intro (by decide)
  exact ((((Seq.mp.liftTree k.intro.intro.intro.proof).mp b).mp i).mp t).mp v

def pointwise : Tree (imp projected (imp graphs result)) := by
  let Γ := [graphs,projected]
  have p : Seq Γ projected := Seq.top.weak
  have b : Seq Γ base := ((Seq.mp.liftTree domain).mp p.first).mp Seq.top
  have d := Height.unpack [20,21,6,22] inside (by decide)
  exact ((((Seq.mp.liftTree d.intro.intro.intro.proof).mp b).mp p).mp
    (Seq.mp.liftTree slots)).intro.intro.proof

def members : Tree (imp elementary CriticalMove.members) := by
  let z := imp graphs result
  have m : Seq [projected] z := (Seq.mp.liftTree pointwise).mp Seq.top
  have d : Seq [projected] (all 31 (all 32 (all 41 (all 42 z)))) := by
    have fr {v : Nat} (h : projected.occurs v = false) : Fresh v [projected] := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact h
    exact Seq.gen 31 (Seq.gen 32 (Seq.gen 41 (Seq.gen 42 m (fr (by decide)))
      (fr (by decide))) (fr (by decide))) (fr (by decide))
  have t : Seq [projected] CriticalMove.members := Alpha.convert d (by decide)
  exact (Tree.mp (Tree.mp (Tree.leaf (.apply elementary projected CriticalMove.members))
    (Tree.mp (Tree.leaf (.const _ _)) t.intro.proof)) AtomicClause.derive)

def proof : Checked (imp elementary CriticalMove.members) := compile members

theorem membersPrf :
    B.Prf .zf (code members) (toB (imp elementary CriticalMove.members)).code = true :=
  checked members

#check membersPrf
#print axioms membersPrf
end LTF.C.Hilbert.MemberTest

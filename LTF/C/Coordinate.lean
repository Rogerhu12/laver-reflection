import LTF.C.EntryCanon
import LTF.C.Transport

/-! Reading a member test at a named coordinate of a tuple.
The uniqueness clause is only used on indices in the domain. -/
namespace LTF.C.Hilbert.Coordinate
open Formula EntryCanon

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def total (f d : Nat) := all 36 (imp (mem 36 d)
  (ex 37 (conj (query f 36 37) (all 38 (imp (query f 36 38) (eq 37 38))))))
def singleAt (f i : Nat) := all 39 (all 40
  (imp (query f i 39) (imp (query f i 40) (eq 39 40))))
def single (f d : Nat) := all 36 (imp (mem 36 d) (singleAt f 36))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def unique : Tree (all 50 (all 51 (imp (total 50 51) (single 50 51)))) := by
  let Γ := [query 50 36 40,query 50 36 39,mem 36 51,total 50 51]
  have t : Seq Γ (total 50 51) := Seq.top.weak.weak.weak
  have a : Seq Γ (query 50 36 39) := Seq.top.weak
  have b : Seq Γ (query 50 36 40) := Seq.top
  have z : Seq Γ (eq 39 40) := by
    apply Seq.obtainEx (t.spec.mp Seq.top.weak.weak) _ (fresh (by decide)) (by decide)
    let p := conj (query 50 36 37) (all 38 (imp (query 50 36 38) (eq 37 38)))
    have u : Seq (p::Γ) p := Seq.top
    have x : Seq (p::Γ) (imp (query 50 36 39) (eq 37 39)) :=
      u.second.inst 39 (by decide)
    have y : Seq (p::Γ) (imp (query 50 36 40) (eq 37 40)) :=
      u.second.inst 40 (by decide)
    exact eqMove (x.mp a.weak) (y.mp b.weak) rfl
  have q := Seq.gen 39 (Seq.gen 40 z.intro.intro (fresh (by decide))) (fresh (by decide))
  have u := Seq.gen 36 q.intro (fresh (by decide))
  exact Tree.generalize 50 (Tree.generalize 51 u.intro.proof)

def name (s x y : Nat) := conj (query s 20 x) (query s 21 y)
def index := conj (mem 20 6) (mem 21 6)
def atValues (s x y : Nat) := conj (query s 20 x) (conj (query s 21 y) (mem x y))
def value (s : Nat) := ex 45 (ex 46 (atValues s 45 46))

def read : Tree (all 50 (all 51 (all 52 (imp index (imp (total 50 6)
    (imp (name 50 51 52) (iff (value 50) (mem 51 52)))))))) := by
  let Γ := [name 50 51 52,total 50 6,index]
  have h : Seq Γ (name 50 51 52) := Seq.top
  have i : Seq Γ index := Seq.top.weak.weak
  have d : Seq Γ (imp (total 50 6) (single 50 6)) :=
    (Seq.mp.liftTree unique).spec.inst 6 (by decide)
  have u := d.mp Seq.top.weak
  have a : Seq Γ (imp (mem 20 6) (singleAt 50 20)) := u.inst 20 (by decide)
  have b : Seq Γ (imp (mem 21 6) (singleAt 50 21)) := u.inst 21 (by decide)
  have x : Seq Γ (imp (query 50 20 45) (imp (query 50 20 51) (eq 45 51))) :=
    ((a.mp i.first).inst 45 (by decide)).inst 51 (by decide)
  have y : Seq Γ (imp (query 50 21 46) (imp (query 50 21 52) (eq 46 52))) :=
    ((b.mp i.second).inst 46 (by decide)).inst 52 (by decide)
  have f : Seq Γ (imp (value 50) (mem 51 52)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := atValues 50 45 46 :: ex 46 (atValues 50 45 46) :: value 50 :: Γ
    have v : Seq Δ (atValues 50 45 46) := Seq.top
    have e := (x.weak.weak.weak.mp v.first).mp h.first.weak.weak.weak
    have g := (y.weak.weak.weak.mp v.second.first).mp h.second.weak.weak.weak
    have m : Seq Δ (mem 51 46) := eqMove e v.second.second rfl
    exact eqMove g m rfl
  have r : Seq Γ (imp (mem 51 52) (value 50)) := by
    apply Seq.intro
    let Δ := mem 51 52 :: Γ
    have v : Seq Δ (atValues 50 51 52) := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    have w : Seq Δ (ex 46 (atValues 50 51 46)) := by
      apply Seq.deny v.weak
      have n : Seq (all 46 (neg (atValues 50 51 46))::Δ) (all 46 (neg (atValues 50 51 46))) :=
        Seq.top
      exact n.inst 52 (by decide)
    apply Seq.deny w.weak
    have n : Seq (all 45 (neg (ex 46 (atValues 50 45 46)))::Δ)
        (all 45 (neg (ex 46 (atValues 50 45 46)))) := Seq.top
    exact n.inst 51 (by decide)
  exact Tree.generalize 50 (Tree.generalize 51 (Tree.generalize 52
    (Seq.pair f r).intro.intro.intro.proof))

def transport (i : Nat) := ex 45 (ex 46 (conj (query 10 i 45)
  (conj (query 11 i 46) (query 5 45 46))))
def moves := all 36 (imp (mem 36 6) (transport 36))
def point := conj (mem 36 6) (conj (mem 51 3) (conj (query 10 36 51) (query 5 51 52)))

def coordinate : Tree (imp (total 10 6) (imp (total 5 3) (imp moves
    (all 36 (all 51 (all 52 (imp point (query 11 36 52)))))))) := by
  let Γ := [point,moves,total 5 3,total 10 6]
  have a : Seq Γ point := Seq.top
  have t : Seq Γ moves := Seq.top.weak
  have s : Seq Γ (imp (total 10 6) (single 10 6)) :=
    ((Seq.mp.liftTree unique).inst 10 (by decide)).inst 6 (by decide)
  have k : Seq Γ (imp (total 5 3) (single 5 3)) :=
    ((Seq.mp.liftTree unique).inst 5 (by decide)).inst 3 (by decide)
  have b : Seq Γ (imp (mem 51 3) (singleAt 5 51)) :=
    (k.mp Seq.top.weak.weak).inst 51 (by decide)
  have x : Seq Γ (imp (query 10 36 45) (imp (query 10 36 51) (eq 45 51))) :=
    (((s.mp Seq.top.weak.weak.weak).spec.mp a.first).inst 45 (by decide)).inst 51 (by decide)
  have y : Seq Γ (imp (query 5 51 46) (imp (query 5 51 52) (eq 46 52))) :=
    ((b.mp a.second.first).inst 46 (by decide)).inst 52 (by decide)
  have z : Seq Γ (query 11 36 52) := by
    apply Seq.obtainEx (t.spec.mp a.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let body := conj (query 10 36 45) (conj (query 11 36 46) (query 5 45 46))
    let Δ := body::ex 46 body::Γ
    have h : Seq Δ body := Seq.top
    have e := (x.weak.weak.mp h.first).mp a.second.second.first.weak.weak
    have m : Seq Δ (query 5 51 46) := eqMove e h.second.second (by decide)
    have g := (y.weak.weak.mp m).mp a.second.second.second.weak.weak
    exact eqMove g h.second.first (by decide)
  have q := Seq.gen 51 (Seq.gen 52 z.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 36 q (fresh (by decide))).intro.intro.intro.proof

def inDomain := conj (mem 31 3) (mem 32 3)
def graphs := conj (query 5 31 41) (query 5 32 42)

def move : Tree (imp (total 10 6) (imp (total 5 3) (imp moves (imp index
    (imp inDomain (imp (name 10 31 32) (imp graphs (name 11 41 42)))))))) := by
  let Γ := [graphs,name 10 31 32,inDomain,index,moves,total 5 3,total 10 6]
  have g : Seq Γ graphs := Seq.top
  have a : Seq Γ (name 10 31 32) := Seq.top.weak
  have b : Seq Γ inDomain := Seq.top.weak.weak
  have i : Seq Γ index := Seq.top.weak.weak.weak
  have m : Seq Γ moves := Seq.top.weak.weak.weak.weak
  have s : Seq Γ (total 5 3) := Seq.top.weak.weak.weak.weak.weak
  have t : Seq Γ (total 10 6) := Seq.top.weak.weak.weak.weak.weak.weak
  have c := (((Seq.mp.liftTree coordinate).mp t).mp s).mp m
  have x : Seq Γ (imp (conj (mem 20 6) (conj (mem 31 3)
      (conj (query 10 20 31) (query 5 31 41)))) (query 11 20 41)) :=
    ((c.inst 20 (by decide)).inst 31 (by decide)).inst 41 (by decide)
  have y : Seq Γ (imp (conj (mem 21 6) (conj (mem 32 3)
      (conj (query 10 21 32) (query 5 32 42)))) (query 11 21 42)) :=
    ((c.inst 21 (by decide)).inst 32 (by decide)).inst 42 (by decide)
  have l := x.mp (Seq.pair i.first (Seq.pair b.first (Seq.pair a.first g.first)))
  have r := y.mp (Seq.pair i.second (Seq.pair b.second (Seq.pair a.second g.second)))
  exact (Seq.pair l r).intro.intro.intro.intro.intro.intro.intro.proof

end LTF.C.Hilbert.Coordinate

import LTF.U1.Boundary

/-! G04. Separate the diagonal inside Vγ and restrict the given graph
by its first coordinate. No range bound for the restricted map is needed. -/
namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (layered identity restricts restricted)
open EntryCanon (query)
open Descent (edge)
open Ordered (op)

namespace Maps
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : Alpha.check 64 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 64 p q e)).mp d

private def existsAt {Γ : List Formula} {p : Formula} {i : Nat} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def graph (f d : Nat) := conj
  (all 36 (imp (mem 36 f) (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38))))))
  (Coordinate.total f d)

private def entries := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

private def diagonal (w : Nat) := ex 37 (conj (mem 37 30) (op w 37 37))
private def law := all 0 (iff (mem 0 92) (conj (mem 0 30) (diagonal 0)))

private def separate : Tree (ex 92 law) := by
  let p := diagonal 0
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have b : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 30) (diagonal 0))))) := a.inst 30 (by decide)
  exact (convert b (q := ex 92 law) (by decide)).proof

private def clean : Rule law
    (all 36 (imp (mem 36 92) (ex 37 (ex 38 (conj (mem 37 30) (op 36 37 38)))))) := by
  let Γ := [mem 36 92,law]
  have a : Seq Γ law := Seq.top.weak
  have b : Seq Γ (iff (mem 36 92) (conj (mem 36 30) (diagonal 36))) :=
    a.inst 36 (by decide)
  have d : Seq Γ (ex 37 (ex 38 (conj (mem 37 30) (op 36 37 38)))) := by
    apply Seq.obtainEx (b.first.mp Seq.top).second _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (existsAt 37 Seq.top (by decide))
  exact (Seq.gen 36 d.intro (fresh (by decide))).intro.proof

/-- The same member of the diagonal admits two pair presentations. -/
private def unique : Rule law (imp (query 92 36 38) (eq 36 38)) := by
  let Γ := [query 92 36 38,law]
  have a : Seq Γ law := Seq.top.weak
  have b : Seq Γ (iff (mem 16 92) (conj (mem 16 30) (diagonal 16))) :=
    a.inst 16 (by decide)
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have k : Seq Γ (imp (op 16 37 37) (imp (op 16 36 38) (conj (eq 37 36) (eq 37 38)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide)).inst 37 (by decide)).inst 37
      (by decide)).inst 36 (by decide)).inst 38 (by decide)
  have d : Seq Γ (eq 36 38) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let r := conj (mem 16 92) (op 16 36 38)
    have h : Seq (r::Γ) r := Seq.top
    apply Seq.obtainEx (b.first.weak.mp h.first).second _ (fresh (by decide)) (by decide)
    let u := conj (mem 37 30) (op 16 37 37)
    have v : Seq (u::r::Γ) u := Seq.top
    have e := (k.weak.weak.mp v.second).mp h.second.weak
    exact eqMove e.first e.second rfl
  exact d.intro.intro.proof

private def reflexive := all 36 (imp (mem 36 30) (query 92 36 36))

private def diagonalQueries : Rule (LevelQuery.cells 30) (imp law reflexive) := by
  let Γ := [mem 36 30,law,LevelQuery.cells 30]
  have a : Seq Γ law := Seq.top.weak
  have b : Seq Γ (iff (mem 16 92) (conj (mem 16 30) (diagonal 16))) :=
    a.inst 16 (by decide)
  have c : Seq Γ (LevelQuery.cells 30) := Seq.top.weak.weak
  have p : Seq Γ (imp (conj (mem 36 30) (mem 36 30)) (query 30 36 36)) :=
    (c.inst 36 (by decide)).inst 36 (by decide)
  have d : Seq Γ (query 92 36 36) := by
    apply Seq.obtainEx (p.mp (Seq.pair Seq.top Seq.top)) _ (fresh (by decide)) (by decide)
    let r := conj (mem 16 30) (op 16 36 36)
    have h : Seq (r::Γ) r := Seq.top
    have m : Seq (r::Γ) (diagonal 16) := existsAt 36 (Seq.pair Seq.top.weak h.second) (by decide)
    exact Seq.witness 16 (Seq.pair (b.second.weak.mp (Seq.pair h.first m)) h.second)
  exact (Seq.gen 36 d.intro (fresh (by decide))).intro.intro.proof

private def identityFromLaw : Rule (LevelQuery.cells 30) (imp law identity) := by
  let Γ := [law,LevelQuery.cells 30]
  have a : Seq Γ law := Seq.top
  have d : Seq Γ reflexive := ((Seq.mp.liftTree diagonalQueries).mp Seq.top.weak).mp a
  have t : Seq Γ (Coordinate.total 92 30) := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have u := Seq.gen 38 ((Seq.mp.liftTree unique).mp a) (fresh (by decide))
    exact existsAt 36 (Seq.pair (d.spec.weak.mp Seq.top) u.weak) (by decide)
  have g : Seq Γ (graph 92 30) := Seq.pair ((Seq.mp.liftTree clean).mp a) t
  have f : Seq Γ (OpenB.read (B.EmbeddingFormula.functionOn (92 : Fin 100) 30)) :=
    convert g (by decide)
  have k : Seq Γ (iff (query 92 36 36) (edge 92 36 36)) :=
    (((Seq.mp.liftTree entries).inst 92 (by decide)).inst 36 (by decide)).inst 36 (by decide)
  have l := Seq.gen 36 (Seq.intro (k.first.weak.mp (d.spec.weak.mp Seq.top))) (fresh (by decide))
  have r : Seq Γ identity := Seq.pair f (convert l (by decide))
  exact r.intro.intro.proof

def diagonalGraph : Rule (LevelQuery.cells 30) (ex 92 identity) := by
  have d : Seq [LevelQuery.cells 30] (ex 92 identity) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    exact Seq.witness 92 (((Seq.mp.liftTree identityFromLaw).mp Seq.top.weak).mp Seq.top)
  exact d.intro.proof

private def agreement (f d : Nat) := all 37 (imp (mem 37 d)
  (all 38 (iff (query 53 37 38) (query f 37 38))))

/-- Separation gives exact domain, and agreement transfers the original
existence and unrestricted uniqueness at every retained index. -/
private def truncate : Rule (Coordinate.total 52 51)
    (ex 53 (conj (graph 53 51) (agreement 52 51))) := by
  let Γ := [Truncated.definition,Coordinate.total 52 51]
  have a : Seq Γ Truncated.definition := Seq.top
  have c : Seq Γ Truncated.clean := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have u : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) :=
      a.inst 36 (by decide)
    exact (u.first.weak.mp Seq.top).second
  have v := (Seq.mp.liftTree Truncated.lookup).mp a
  have t := ((Seq.mp.liftTree TruncatedMap.preserves).mp v).mp Seq.top.weak
  have z : Seq Γ (conj (graph 53 51) (agreement 52 51)) := Seq.pair (Seq.pair c t) v
  have d : Seq [Coordinate.total 52 51] (ex 53 (conj (graph 53 51) (agreement 52 51))) :=
    Seq.obtainEx (Seq.mp.liftTree Truncated.separate) (Seq.witness 53 z)
      (fresh (by decide)) (by decide)
  exact d.intro.proof

private def converted : Rule (conj (graph 53 30) (agreement 86 30)) restricts := by
  let Γ := [conj (graph 53 30) (agreement 86 30)]
  have h : Seq Γ (conj (graph 53 30) (agreement 86 30)) := Seq.top
  have f : Seq Γ (OpenB.read (B.EmbeddingFormula.functionOn (53 : Fin 100) 30)) :=
    convert h.first (by decide)
  have a : Seq Γ (iff (query 53 37 38) (edge 53 37 38)) :=
    (((Seq.mp.liftTree entries).inst 53 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have b : Seq Γ (iff (query 86 37 38) (edge 86 37 38)) :=
    (((Seq.mp.liftTree entries).inst 86 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have c := (h.second.spec.weak.mp Seq.top).spec
  have l := Seq.intro (b.first.weak.weak.mp (c.first.weak.mp (a.second.weak.weak.mp Seq.top)))
  have r := Seq.intro (a.first.weak.weak.mp (c.second.weak.mp (b.second.weak.weak.mp Seq.top)))
  have v := Seq.gen 38 (Seq.pair l r) (fresh (by decide))
  have w := Seq.gen 37 v.intro (fresh (by decide))
  have z : Seq Γ restricts := Seq.pair f (convert w (by decide))
  exact z.intro.proof

def restrictionGraph : Rule (Coordinate.total 86 30) (ex 53 restricts) := by
  have u : Seq [] (all 51 (all 52 (imp (Coordinate.total 52 51)
      (ex 53 (conj (graph 53 51) (agreement 52 51)))))) :=
    ⟨Tree.generalize 51 (Tree.generalize 52 truncate)⟩
  have v : Seq [] (imp (Coordinate.total 86 30)
      (ex 53 (conj (graph 53 30) (agreement 86 30)))) :=
    (u.inst 30 (by decide)).inst 86 (by decide)
  exact U1.cut v.proof (Stage.liftEx 53 converted)

private def rankData (i v : Nat) :=
  ((conj OpenB.low OpenB.domainStage).change 1 i).change 3 v

private def forDiagonal : Rule layered (LevelQuery.cells 30) := by
  have h : Seq [layered] layered := Seq.top
  have u : Seq [layered] (imp (rankData 27 30) (LevelQuery.cells 30)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.domainPairs))).inst 27
      (by decide)).inst 30 (by decide)
  have p : Seq [layered] (rankData 27 30) :=
    convert (Seq.pair h.second.first.first h.second.second.first) (by decide)
  exact (u.mp p).intro.proof

private def sourceTransitive : Rule layered (Endpoint.trans 84) := by
  have h : Seq [layered] layered := Seq.top
  have r := h.first.second.first
  have u : Seq [layered] (imp (rankData 82 84) (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst 82
      (by decide)).inst 84 (by decide)
  have p : Seq [layered] (rankData 82 84) :=
    convert (Seq.pair r.first r.second.second.second.second.first) (by decide)
  exact (u.mp p).intro.proof

private def bounds := conj (Endpoint.trans 84) (conj (mem 30 91) (mem 91 84))

/-- Two uses of transitivity put every input from Vγ inside Vλ. -/
private def inside : Rule bounds (imp (Coordinate.total 86 84) (Coordinate.total 86 30)) := by
  let Γ := [Coordinate.total 86 84,bounds]
  have h : Seq Γ bounds := Seq.top.weak
  have t : Seq Γ (Coordinate.total 86 84) := Seq.top
  have s : Seq Γ (imp (mem 91 84) (all 41 (imp (mem 41 91) (mem 41 84)))) :=
    h.first.inst 91 (by decide)
  have v : Seq Γ (imp (mem 30 91) (mem 30 84)) := (s.mp h.second.second).inst 30 (by decide)
  have w : Seq Γ (imp (mem 30 84) (all 41 (imp (mem 41 30) (mem 41 84)))) :=
    h.first.inst 30 (by decide)
  have k : Seq Γ (imp (mem 36 30) (mem 36 84)) :=
    (w.mp (v.mp h.second.first)).inst 36 (by decide)
  exact (Seq.gen 36 (Seq.intro (t.spec.weak.mp (k.weak.mp Seq.top)))
    (fresh (by decide))).intro.intro.proof

private def forRestriction : Rule layered (Coordinate.total 86 30) := by
  have h : Seq [layered] layered := Seq.top
  have a := (Seq.mp.liftTree sourceTransitive).mp h
  have b : Seq [layered] bounds := Seq.pair a h.second.second.second.second
  have t : Seq [layered] (Coordinate.total 86 84) :=
    convert h.first.second.second.first.first.first.second (by decide)
  exact (((Seq.mp.liftTree inside).mp b).mp t).intro.proof

def twoGraphs : Rule layered (conj (ex 92 identity) (ex 53 restricts)) :=
  U1.both (U1.cut forDiagonal diagonalGraph) (U1.cut forRestriction restrictionGraph)

end Maps

set_option maxRecDepth 8192 in
/-- G04. Both witnesses use the level in slot 30 from the same layered data. -/
def maps : Rule layered (Height.block [92,53] restricted) := by
  have d : Seq [layered] layered := Seq.top
  have e := (Seq.mp.liftTree Maps.twoGraphs).mp d
  have z : Seq [layered] (ex 92 (ex 53 restricted)) := by
    apply Seq.obtainEx e.first _ _ (by decide)
    · apply Seq.obtainEx e.second.weak _ _ (by decide)
      · exact Seq.witness 92 (Seq.witness 53
          (Seq.pair d.weak.weak (Seq.pair Seq.top.weak Seq.top)))
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|m
        · decide
        · obtain rfl := List.mem_singleton.mp m
          decide
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      decide
  exact z.intro.proof

end LTF.UG1

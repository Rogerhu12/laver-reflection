import LTF.C.RankPair

/-!
# A common cover inside the top level

The doubleton of the given sets belongs to the top level. Its membership
witness gives an earlier level containing both sets. This level is
transitive, so it contains both as subsets as well. Reflexive inclusion
makes the level itself an element of the top level.
-/
namespace LTF.C.Hilbert.RankCover
open Formula
open RankRule (sub H D)
open RankPair (earlier layer rule test)

def input := conj RankPair.input (Endpoint.trans 30)
def result := all 51 (all 54 (imp (conj (mem 51 31) (mem 54 31))
  (ex 60 (conj (mem 60 31) (conj (sub 51 60) (sub 54 60))))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def existsAt {Γ : List Formula} {i : Nat} {p : Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def both := conj (mem 51 31) (mem 54 31)
private def doubleton := Restriction.unordered 38 51 54 16
private def entry := conj doubleton (mem 38 31)
private def lower := earlier 30 38 59 60
private def cover := ex 60 (conj (mem 60 31) (conj (sub 51 60) (sub 54 60)))
private def outside := [both,input]
private def middle := entry::outside
private def inside := lower::ex 60 lower::middle

private def levelAt : Tree (imp RankBridge.raw (imp (transitive 30) (imp (mem 59 30)
    (imp (EntryCanon.query H 59 60) (RankStep.levelTransitive 60))))) := by
  have h : Seq [] (all 30 (all 31 (all D (imp RankBridge.raw (imp (transitive D)
      (imp (mem 30 D) (imp (layer 30 31) (RankStep.levelTransitive 31)))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize D RankBridge.level))⟩
  exact (((h.inst 59 (by decide)).inst 60 (by decide)).inst 30 (by decide)).proof

private def topRule : Seq middle (rule 30 31) := by
  have p : Seq middle input := Seq.top.weak.weak
  have d : Seq middle (imp (layer 30 31) (rule 30 31)) :=
    (p.first.first.inst 30 (by decide)).inst 31 (by decide)
  exact d.mp p.first.second.first

private def inTop : Seq inside (mem 60 31) := by
  have b : Seq inside lower := Seq.top
  have r : Seq middle (iff (mem 60 31) (test 30 60)) := topRule.inst 60 (by decide)
  have s : Seq inside (sub 60 60) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have u : Seq inside (earlier 30 60 59 60) := Seq.pair b.first (Seq.pair b.second.first s)
  have v : Seq inside (ex 13 (earlier 30 60 59 13)) := existsAt 60 u (by decide)
  have q : Seq inside (test 30 60) := existsAt 59 v (by decide)
  exact r.second.weak.weak.mp q

private def members : Seq inside (conj (mem 51 60) (mem 54 60)) := by
  have b : Seq inside lower := Seq.top
  have p : Seq inside entry := Seq.top.weak.weak
  have l : Seq inside (iff (mem 51 38) (imp (neg (eq 51 51)) (eq 51 54))) :=
    p.first.inst 51 (by decide)
  have r : Seq inside (iff (mem 54 38) (imp (neg (eq 54 51)) (eq 54 54))) :=
    p.first.inst 54 (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 51)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl 54)))
  have u : Seq inside (imp (mem 51 38) (mem 51 60)) := b.second.second.inst 51 (by decide)
  have v : Seq inside (imp (mem 54 38) (mem 54 60)) := b.second.second.inst 54 (by decide)
  exact Seq.pair (u.mp x) (v.mp y)

private def makeCover : Seq inside cover := by
  have p : Seq middle input := Seq.top.weak.weak
  have t : Seq middle (transitive 30) := Alpha.convert p.second (by decide)
  have b : Seq inside lower := Seq.top
  have s := ((Seq.mp.liftTree levelAt).mp p.first.first).mp t
  have a := (s.weak.weak.mp b.first).mp b.second.first
  have u : Seq inside (imp (mem 51 60) (sub 51 60)) := a.inst 51 (by decide)
  have v : Seq inside (imp (mem 54 60) (sub 54 60)) := a.inst 54 (by decide)
  exact Seq.witness 60 (Seq.pair inTop (Seq.pair (u.mp members.first) (v.mp members.second)))

private def fromPair : Seq middle cover := by
  have p : Seq middle entry := Seq.top
  have t : Seq middle (iff (mem 38 31) (test 30 38)) := topRule.inst 38 (by decide)
  have w : Seq middle (ex 59 (ex 60 lower)) := Alpha.convert (t.first.mp p.second) (by decide)
  apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
  exact Seq.obtainEx Seq.top makeCover (fresh (by decide)) (by decide)

def derive : Tree (imp input result) := by
  have p : Seq outside input := Seq.top.weak
  have s := (Seq.mp.liftTree RankPair.derive).mp p.first
  have u : Seq outside (imp both (ex 38 entry)) :=
    (s.inst 51 (by decide)).inst 54 (by decide)
  have a : Seq outside cover :=
    Seq.obtainEx (u.mp Seq.top) fromPair (fresh (by decide)) (by decide)
  exact (Seq.gen 51 (Seq.gen 54 a.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def sentence := closed (imp input result)
def closedProof : Tree sentence := Tree.bindAll derive

end LTF.C.Hilbert.RankCover

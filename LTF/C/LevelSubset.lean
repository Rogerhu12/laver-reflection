import LTF.C.RankBridge

/-!
# Downward closure under subsets at a queried rank level

The rank equation supplies an earlier index and a level containing all
elements of the original set. We reuse these witnesses for its subset.
No transitivity, totality or uniqueness of the hierarchy is needed here.
-/
namespace LTF.C.Hilbert.LevelSubset
open Formula
open EntryCanon (query)
open RankRule (H)

def input := conj RankBridge.raw (query H 30 31)
def result := all 32 (imp (mem 32 31) (all 33
  (imp (all 34 (imp (mem 34 33) (mem 34 32))) (mem 33 31))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def prev (x : Nat) :=
  conj (mem 2 30) (conj (query H 2 13) (RankRule.sub x 13))
private def lower (x : Nat) := ex 2 (ex 13 (prev x))
private def incl := all 34 (imp (mem 34 33) (mem 34 32))

private def shrink : Tree (imp (lower 32) (imp incl (lower 33))) := by
  have d : Seq [incl,lower 32] (lower 33) := by
    have u : Seq [incl,lower 32] (lower 32) := Seq.top.weak
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have a : Seq [ex 13 (prev 32),incl,lower 32] (ex 13 (prev 32)) := Seq.top
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    let Δ := [prev 32,ex 13 (prev 32),incl,lower 32]
    have p : Seq Δ (prev 32) := Seq.top
    have s : Seq Δ incl := Seq.top.weak.weak
    have i : Seq Δ (imp (mem 16 33) (mem 16 32)) := s.inst 16 (by decide)
    have t : Seq Δ (RankRule.sub 33 13) :=
      Seq.gen 16 (Seq.intro (p.second.second.spec.weak.mp (i.weak.mp Seq.top)))
        (fresh (by decide))
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair p.first (Seq.pair p.second.first t)))
  exact d.intro.intro.proof

def derive : Tree (imp input result) := by
  have h : Seq [input] input := Seq.top
  have r : Seq [input] (imp (query H 30 31) (all 15 (iff (mem 15 31) (lower 15)))) :=
    (h.first.inst 30 (by decide)).inst 31 (by decide)
  have x : Seq [input] (iff (mem 32 31) (lower 32)) := (r.mp h.second).inst 32 (by decide)
  have y : Seq [input] (iff (mem 33 31) (lower 33)) := (r.mp h.second).inst 33 (by decide)
  have d : Seq [input] result := by
    apply Seq.gen 32 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 33 _ (fresh (by decide))
    apply Seq.intro
    have a : Seq [incl,mem 32 31,input] (lower 32) := x.first.weak.weak.mp Seq.top.weak
    exact y.second.weak.weak.mp (((Seq.mp.liftTree shrink).mp a).mp Seq.top)
  exact d.intro.proof

/-- Slot 10 is the cutting set, 32 the old graph and 14 the new graph.
The flag selects a restriction on the domain alone or on both coordinates. -/
def cut (both : Bool) := all 0 (iff (mem 0 14)
  (conj (mem 0 32) (Restriction.matrix both)))

private def separateGraph (both : Bool) : Tree (ex 14 (cut both)) := by
  let p := Restriction.matrix both
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  cases both <;> exact (d.inst 32 (by decide)).proof

def restriction (both : Bool) := all 32 (imp (mem 32 31)
  (ex 14 (conj (cut both) (mem 14 31))))

/-- Separation constructs the restriction itself and subset closure
keeps it in the same level as the old graph. -/
def graph (both : Bool) : Tree (imp input (restriction both)) := by
  have h : Seq [input] result := (Seq.mp.liftTree derive).mp Seq.top
  have d : Seq [input] (restriction both) := by
    apply Seq.gen 32 _ (fresh (by decide))
    apply Seq.intro
    have s : Seq [mem 32 31,input] (imp (all 34 (imp (mem 34 14) (mem 34 32)))
        (mem 14 31)) := (h.spec.weak.mp Seq.top).inst 14 (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree (separateGraph both)) _ (fresh (by decide))
      (by simp [ex,occurs])
    let Δ := [cut both,mem 32 31,input]
    have c : Seq Δ (cut both) := Seq.top
    have t : Seq Δ (iff (mem 34 14)
        (conj (mem 34 32) ((Restriction.matrix both).change 0 34))) :=
      c.inst 34 (by cases both <;> decide)
    have i := Seq.gen 34 (Seq.intro (t.first.weak.mp Seq.top).first)
      (fresh (by unfold Δ; cases both <;> decide))
    exact Seq.witness 14 (Seq.pair c (s.weak.mp i))
  exact d.intro.proof

end LTF.C.Hilbert.LevelSubset

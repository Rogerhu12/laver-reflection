import LTF.C.RecognitionContamination
import LTF.C.Growth

/-! No set of ordered pairs can serve all old descriptions once a
single representative and its output exist. This is independent of the
external existence of the embedding. -/
namespace LTF.C.Hilbert.C2.Recognition.Junk
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Restriction (unordered)
open Height (T F)
open Descent (edge R)

def bounds := conj (over R 70) (conj (over 70 71) (over 71 72))
def witness := conj bounds (conj (add 72 73 20) enlarged)
def locals := [70,71,72,73,20,74]

/-- Take three successive unions. Adjoin the empty set to the last
one, then adjoin this non-pair to the old trace. -/
def construct : Tree (Height.block locals witness) := by
  have b : Seq [] (all 60 (ex 65 (over 60 65))) := ⟨bound⟩
  have a : Seq [] (all 60 (all 61 (ex 65 (add 60 61 65)))) := ⟨adjoin⟩
  have u : Seq [] (ex 70 (over R 70)) := Alpha.convert (b.inst R (by decide)) (by decide)
  have v : Seq [] (ex 71 (over 70 71)) := Alpha.convert (b.inst 70 (by decide)) (by decide)
  have w : Seq [] (ex 72 (over 71 72)) := Alpha.convert (b.inst 71 (by decide)) (by decide)
  have e : Seq [] (ex 73 (vacuous 73)) := Alpha.convert (Seq.ax .empty) (by decide)
  have m : Seq [] (ex 20 (add 72 73 20)) :=
    Alpha.convert ((a.inst 72 (by decide)).inst 73 (by decide)) (by decide)
  have n : Seq [] (ex 74 (add 3 20 74)) :=
    Alpha.convert ((a.inst 3 (by decide)).inst 20 (by decide)) (by decide)
  have d : Seq [] (Height.block locals witness) := by
    apply Seq.obtainEx u _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx v.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx w.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx e.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx m.weak.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx n.weak.weak.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    let Γ := [add 3 20 74,add 72 73 20,vacuous 73,over 71 72,over 70 71,over R 70]
    have t : Seq Γ (add 72 73 20) := Seq.top.weak
    have p : Seq Γ bounds := Seq.pair Seq.top.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak Seq.top.weak.weak.weak)
    have q : Seq Γ enlarged := Seq.pair (Seq.pair Seq.top.weak.weak t.first) Seq.top
    exact Seq.witness 70 (Seq.witness 71 (Seq.witness 72 (Seq.witness 73
      (Seq.witness 20 (Seq.witness 74 (Seq.pair p (Seq.pair t q)))))))
  exact d.proof

private def inner := conj (unordered 9 74 T 11) (unordered 7 8 9 12)
private def middle := conj (singleton 8 74 10) (ex 9 inner)
private def item := conj (mem 7 R) (ex 8 middle)
private def ctx := [inner,middle,item,edge R 74 T,witness]

/-- J ∈ Z ∈ {Z} ∈ pair ∈ R implies J lies in the third union,
which is itself contained in J. -/
private def loop : Seq ctx (mem 20 20) := by
  have h : Seq ctx witness := Seq.top.weak.weak.weak.weak
  have r : Seq ctx inner := Seq.top
  have s : Seq ctx middle := Seq.top.weak
  have t : Seq ctx item := Seq.top.weak.weak
  have i : Seq ctx (iff (mem 8 7) (imp (neg (eq 8 8)) (eq 8 9))) :=
    r.second.inst 8 (by decide)
  have j : Seq ctx (iff (mem 74 8) (eq 74 74)) := s.first.inst 74 (by decide)
  have m := i.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top))
  have n := j.second.mp (Seq.ax (.refl 74))
  have u : Seq ctx (imp (mem 7 R) (imp (mem 8 7) (mem 8 70))) :=
    (h.first.first.inst 8 (by decide)).inst 7 (by decide)
  have v : Seq ctx (imp (mem 8 70) (imp (mem 74 8) (mem 74 71))) :=
    (h.first.second.first.inst 74 (by decide)).inst 8 (by decide)
  have w : Seq ctx (imp (mem 74 71) (imp (mem 20 74) (mem 20 72))) :=
    (h.first.second.second.inst 20 (by decide)).inst 74 (by decide)
  have k : Seq ctx (imp (mem 20 72) (mem 20 20)) :=
    (h.second.first.second.inst 20 (by decide)).first
  exact k.mp ((w.mp ((v.mp ((u.mp t.first).mp m)).mp n)).mp h.second.second.second.first)

def excluded : Rule witness (neg (edge R 74 T)) := by
  have d : Seq [edge R 74 T,witness] (mem 20 20) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    have t : Seq [item,edge R 74 T,witness] item := Seq.top
    apply Seq.obtainEx t.second _ (clearSlots (by decide)) (by decide)
    have s : Seq [middle,item,edge R 74 T,witness] middle := Seq.top
    exact Seq.obtainEx s.second loop (clearSlots (by decide)) (by decide)
  exact (Seq.deny d (Seq.mp.liftTree CriticalMove.noSelf)).intro.proof

def realized := conj (Guard.old 3) Guard.result
def failure := imp Guard.unguarded (neg realized)

private def clash : Rule witness failure := by
  let Γ := [realized,Guard.unguarded,witness]
  have h : Seq Γ realized := Seq.top
  have u : Seq Γ Guard.unguarded := Seq.top.weak
  have w : Seq Γ witness := Seq.top.weak.weak
  have t := ((Seq.mp.liftTree unchanged).mp w.second.second).mp h.first
  have r : Seq Γ (all F (all T (imp (Guard.old 74)
      (imp Guard.result (edge R 74 T))))) := u.inst 74 (by decide)
  have d := (r.spec.spec.mp t).mp h.second
  have n := (Seq.mp.liftTree excluded).mp w
  exact (Seq.deny d n).intro.intro.proof

def contradictionTree : Tree failure := by
  have h : Seq [witness] failure := ⟨clash⟩
  have k : Seq [Height.block locals witness] failure := Height.unpack locals h (by decide)
  exact Tree.mp k.intro.proof construct

def regression : Checked failure.closed := compile (Tree.bindAll contradictionTree)

#check contradictionTree
#print axioms contradictionTree
#check regression
#print axioms regression
end LTF.C.Hilbert.C2.Recognition.Junk

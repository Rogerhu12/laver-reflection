import LTF.C.TruncatedMap
import LTF.C.RankRule

/-!
# Two membership steps above a common bound

For every pair retained by restriction, the two coordinates are in a
common set. The singleton and the doubleton are subsets of that set,
so their unordered pair is a subset of the next set. The proof needs
only two successive inclusions of power sets.
-/
namespace LTF.C.Hilbert.PairEnvelope
open Formula Ordered
open RankRule (sub)
open Restriction (unordered)
open EntryCanon (query)

def cover (x y : Nat) := all 55 (imp (sub 55 x) (mem 55 y))
def input := conj (conj (sub 51 60) (sub 54 60)) (conj (cover 60 61) (cover 61 62))
def result := all 34 (imp (mem 34 53) (mem 34 62))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def back {Γ : List Formula} {i j : Nat} {p : Formula}
    (e : Seq Γ (eq i j)) (d : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp d

private def pairSub (a b w z : Nat) := imp (conj (mem a z) (mem b z))
  (imp (unordered w a b 19) (sub w z))

/-- A doubleton, with possibly coinciding entries, is included in any
set containing both entries. -/
private def doubleton : Tree (pairSub 40 41 42 60) := by
  let Δ := [mem 16 42,unordered 42 40 41 19,conj (mem 40 60) (mem 41 60)]
  have ab : Seq Δ (conj (mem 40 60) (mem 41 60)) := Seq.top.weak.weak
  have t : Seq Δ (unordered 42 40 41 19) := Seq.top.weak
  have h : Seq Δ (iff (mem 16 42) (imp (neg (eq 16 40)) (eq 16 41))) :=
    t.inst 16 (by decide)
  have d : Seq Δ (mem 16 60) := by
    have n : Seq (neg (mem 16 60)::Δ) (neg (eq 16 40)) :=
      Seq.deny (back (p:=mem 16 60) (i:=16) (j:=40) Seq.top ab.first.weak.weak rfl) Seq.top.weak
    have e := (h.first.mp Seq.top).weak.mp n
    exact Seq.raa (back (p:=mem 16 60) e ab.second.weak rfl) Seq.top
  exact (Seq.gen 16 d.intro (fresh (by decide))).intro.intro.proof

private def general : Seq [] (all 40 (all 41 (all 42 (all 60 (pairSub 40 41 42 60))))) :=
  ⟨.generalize 40 (.generalize 41 (.generalize 42 (.generalize 60 doubleton)))⟩

private def one : Seq [] (pairSub 37 37 17 60) :=
  (((general.inst 37 (by decide)).inst 37 (by decide)).inst 17 (by decide)).spec

private def two : Seq [] (pairSub 37 38 18 60) :=
  (((general.inst 37 (by decide)).inst 38 (by decide)).inst 18 (by decide)).spec

private def outer : Seq [] (pairSub 17 18 34 61) :=
  (((general.inst 17 (by decide)).inst 18 (by decide)).inst 34 (by decide)).inst 61 (by decide)

private def sets := conj (unordered 17 37 37 19)
  (conj (unordered 18 37 38 19) (unordered 34 17 18 19))

private def ctx := [sets,conj (mem 37 60) (mem 38 60),conj (cover 60 61) (cover 61 62)]

private def boundSets : Tree (imp (conj (cover 60 61) (cover 61 62))
    (imp (conj (mem 37 60) (mem 38 60)) (imp sets (mem 34 62)))) := by
  have s : Seq ctx sets := Seq.top
  have a : Seq ctx (conj (mem 37 60) (mem 38 60)) := Seq.top.weak
  have h : Seq ctx (conj (cover 60 61) (cover 61 62)) := Seq.top.weak.weak
  have x : Seq ctx (imp (sub 17 60) (mem 17 61)) := h.first.inst 17 (by decide)
  have y : Seq ctx (imp (sub 18 60) (mem 18 61)) := h.first.inst 18 (by decide)
  have z : Seq ctx (imp (sub 34 61) (mem 34 62)) := h.second.inst 34 (by decide)
  have l := x.mp (((Seq.mp.liftTree one.proof).mp (Seq.pair a.first a.first)).mp s.first)
  have r := y.mp (((Seq.mp.liftTree two.proof).mp a).mp s.second.first)
  have d := z.mp (((Seq.mp.liftTree outer.proof).mp (Seq.pair l r)).mp s.second.second)
  exact d.intro.intro.intro.proof

/-- The ordered pair estimate is independent of graph functionality
and of the sets from which its coordinates were drawn. -/
def boundPair : Tree (imp (conj (cover 60 61) (cover 61 62))
    (imp (conj (mem 37 60) (mem 38 60)) (imp (op 34 37 38) (mem 34 62)))) := by
  let Δ := [op 34 37 38,conj (mem 37 60) (mem 38 60),conj (cover 60 61) (cover 61 62)]
  have h : Seq Δ (op 34 37 38) := Seq.top
  have k : Seq Δ (imp sets (mem 34 62)) :=
    ((Seq.mp.liftTree boundSets).mp Seq.top.weak.weak).mp Seq.top.weak
  have d : Seq Δ (mem 34 62) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have b : Seq (ex 18 sets::Δ) (ex 18 sets) := Seq.top
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    exact k.weak.weak.mp Seq.top
  exact d.intro.intro.intro.proof

/-- Read the original graph entry using the same pair object as in
the separated graph, then use the range bound on the cutoff only. -/
def derive : Tree (imp input (imp Truncated.definition (imp TruncatedMap.rangeOn result))) := by
  let Γ := [mem 34 53,TruncatedMap.rangeOn,Truncated.definition,input]
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have r : Seq Γ TruncatedMap.rangeOn := Seq.top.weak
  have a : Seq Γ Truncated.definition := Seq.top.weak.weak
  have b : Seq Γ (iff (mem 34 53) (conj (mem 34 52) (Truncated.keep 34))) :=
    a.inst 34 (by decide)
  have g := b.first.mp Seq.top
  have x : Seq Γ (imp (mem 37 51) (mem 37 60)) := h.first.first.inst 37 (by decide)
  have y : Seq Γ (imp (mem 38 54) (mem 38 60)) := h.first.second.inst 38 (by decide)
  have d : Seq Γ (mem 34 62) := by
    apply Seq.obtainEx g.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := Truncated.coordinate 34::ex 38 (Truncated.coordinate 34)::Γ
    have t : Seq Δ (Truncated.coordinate 34) := Seq.top
    have e : Seq Δ (query 52 37 38) := by
      let n := all 16 (neg (conj (mem 16 52) (op 16 37 38)))
      have u : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair g.first.weak.weak t.second).weak (u.inst 34 (by decide))
    have l := x.weak.weak.mp t.first
    have v := y.weak.weak.mp ((r.spec.weak.weak.mp t.first).spec.mp e)
    exact (((Seq.mp.liftTree boundPair).mp h.second.weak.weak).mp (Seq.pair l v)).mp t.second
  exact (Seq.gen 34 d.intro (fresh (by decide))).intro.intro.intro.proof

end LTF.C.Hilbert.PairEnvelope

import LTF.UG3.Sample

/-! Restrict a cut condition from i to gamma, including gamma itself.
    The restricted graph need agree with K only on the original domain. -/
namespace LTF.UG3.Narrow
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D K i)
open Descent (edge)
open Interpolation (indices)
set_option maxRecDepth 4096

theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def le (a b : Nat) := imp (neg (mem a b)) (eq a b)
def motion (g : Nat) := ex 101 (conj (mem 101 100) (neg (edge g 101 101)))
def exitAt (g : Nat) := conj (mem 102 100) (conj (edge g 102 103) (neg (mem 103 100)))
def out (g : Nat) := ex 102 (ex 103 (exitAt g))
def long := all 100 (imp (le 100 i) (imp (motion K) (out K)))
def levels := conj (Endpoint.trans 27) (conj (Endpoint.trans i) (conj (mem 27 i) indices))
private def located := all 101 (imp (mem 101 100) (mem 101 D))

private def cutIn : Rule levels (imp (le 100 27) (le 100 i)) := by
  let Γ := [neg (mem 100 i),le 100 27,levels]
  have h : Seq Γ levels := Seq.top.weak.weak
  have x : Seq Γ (le 100 27) := Seq.top.weak
  have n : Seq Γ (neg (mem 100 i)) := Seq.top
  have s : Seq Γ (imp (mem 27 i) (all 41 (imp (mem 41 27) (mem 41 i)))) :=
    h.second.first.inst 27 (by decide)
  have t : Seq Γ (imp (mem 100 27) (mem 100 i)) :=
    (s.mp h.second.second.first).inst 100 (by decide)
  have e := x.mp (Seq.deny (t.weak.mp Seq.top) n.weak)
  have y : Seq Γ (neg (mem 27 i)) := eqMove e n rfl
  exact (Seq.boom (q := eq 100 i) h.second.second.first y).intro.intro.intro.proof

private def contained : Rule levels (imp (le 100 27) located) := by
  let Γ := [mem 101 100,le 100 27,levels]
  have h : Seq Γ levels := Seq.top.weak.weak
  have x : Seq Γ (le 100 27) := Seq.top.weak
  have y : Seq Γ (mem 101 100) := Seq.top
  have a : Seq Γ (imp (mem 100 27) (all 41 (imp (mem 41 100) (mem 41 27)))) :=
    h.first.inst 100 (by decide)
  have b : Seq (neg (mem 101 27)::Γ) (neg (mem 100 27)) := by
    apply Seq.deny _ (Seq.top (p := neg (mem 101 27))).weak
    have t : Seq (mem 100 27::neg (mem 101 27)::Γ) (imp (mem 101 100) (mem 101 27)) :=
      (a.weak.weak.mp Seq.top).inst 101 (by decide)
    exact t.mp y.weak.weak
  have z : Seq Γ (mem 101 27) := Seq.raa (eqMove (x.weak.mp b) y.weak rfl) Seq.top
  have d : Seq Γ (imp (mem 101 27) (mem 101 D)) := h.second.second.second.inst 101 (by decide)
  exact (Seq.gen 101 (d.mp z).intro (fresh (by decide))).intro.intro.proof

private def links := conj located (agrees K 108)
private def up : Rule links (imp (motion 108) (motion K)) := by
  let v := conj (mem 101 100) (neg (edge 108 101 101))
  let Γ := [v,links]
  have h : Seq Γ links := Seq.top.weak
  have a : Seq Γ v := Seq.top
  have q : Seq Γ (imp (mem 101 D) (all 105 (iff (edge K 101 105) (edge 108 101 105)))) :=
    h.second.inst 101 (by decide)
  have f : Seq Γ (iff (edge K 101 101) (edge 108 101 101)) :=
    (q.mp (h.first.spec.mp a.first)).inst 101 (by decide)
  have n := Seq.deny (f.first.weak.mp Seq.top) a.second.weak
  have w := Seq.witness 101 (Seq.pair a.first n)
  exact (Height.unpack [101] w (by decide)).intro.intro.proof

private def down : Rule links (imp (out K) (out 108)) := by
  let Γ := [exitAt K,links]
  have h : Seq Γ links := Seq.top.weak
  have a : Seq Γ (exitAt K) := Seq.top
  have d : Seq Γ (imp (mem 102 100) (mem 102 D)) := h.first.inst 102 (by decide)
  have q : Seq Γ (imp (mem 102 D) (all 105 (iff (edge K 102 105) (edge 108 102 105)))) :=
    h.second.inst 102 (by decide)
  have f : Seq Γ (iff (edge K 102 103) (edge 108 102 103)) :=
    (q.mp (d.mp a.first)).inst 103 (by decide)
  have w : Seq Γ (out 108) := Seq.witness 102 (Seq.witness 103
    (Seq.pair a.first (Seq.pair (f.first.mp a.second.first) a.second.second)))
  exact (Height.unpack [102,103] w (by decide)).intro.intro.proof

def escape : Rule levels (imp long (imp (agrees K 108) (escapes 108))) := by
  let Γ := [motion 108,le 100 27,agrees K 108,long,levels]
  have h : Seq Γ levels := Seq.top.weak.weak.weak.weak
  have v : Seq Γ long := Seq.top.weak.weak.weak
  have d := ((Seq.mp.liftTree contained).mp h).mp Seq.top.weak
  have r := ((Seq.mp.liftTree cutIn).mp h).mp Seq.top.weak
  have s : Seq Γ links := Seq.pair d Seq.top.weak.weak
  have m := ((Seq.mp.liftTree up).mp s).mp Seq.top
  have u := ((Seq.mp.liftTree down).mp s).mp ((v.spec.mp r).mp m)
  exact (Seq.gen 100 u.intro.intro (fresh (by decide))).intro.intro.intro.proof

end LTF.UG3.Narrow

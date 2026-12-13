import LTF.C.GeometryLevels

/-! Ordinality of all three indices follows from the original range
bound and the two final strict increases. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula LTF
open OpenB (read)
set_option maxRecDepth 8192

private theorem ordFresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def ordAt (a : Fin 100) := read (B.EmbeddingFormula.ordinal a)
def orderAt (a : Nat) := conj (transitive a)
  (conj (all 40 (imp (mem 40 a) (transitive 40)))
    (all 40 (all 41 (imp (conj (mem 40 a) (mem 41 a))
      (imp (neg (imp (neg (mem 40 41)) (eq 40 41))) (mem 41 40))))))

private def ordDown : Rule (ordAt 82) (all 96 (imp (mem 96 82) (ordAt 96))) := by
  let Γ := [mem 96 82,ordAt 82]
  have a : Seq Γ (ordAt 82) := Seq.top.weak
  have h : Seq Γ (orderAt 82) := Alpha.convert a (by decide +kernel)
  have s : Seq Γ (imp (mem 96 82) (all 2 (imp (mem 2 96) (mem 2 82)))) :=
    h.first.inst 96 (by decide)
  have u := s.mp Seq.top
  have x : Seq Γ (imp (mem 40 96) (mem 40 82)) := u.inst 40 (by decide)
  have y : Seq Γ (imp (mem 41 96) (mem 41 82)) := u.inst 41 (by decide)
  have t : Seq Γ (imp (mem 96 82) (transitive 96)) := h.second.first.inst 96 (by decide)
  have d : Seq Γ (all 40 (imp (mem 40 96) (transitive 40))) :=
    Seq.gen 40 (Seq.intro (h.second.first.spec.weak.mp (x.weak.mp Seq.top)))
      (ordFresh (by decide +kernel))
  let b := conj (mem 40 96) (mem 41 96)
  have p : Seq (b::Γ) b := Seq.top
  have q := h.second.second.spec.spec.weak.mp (Seq.pair (x.weak.mp p.first) (y.weak.mp p.second))
  have r := Seq.gen 41 q.intro (ordFresh (by decide +kernel))
  have z : Seq Γ (orderAt 96) := Seq.pair (t.mp Seq.top)
    (Seq.pair d (Seq.gen 40 r (ordFresh (by decide +kernel))))
  have v : Seq Γ (ordAt 96) := Alpha.convert z (by decide +kernel)
  exact (Seq.gen 96 v.intro (ordFresh (by decide +kernel))).intro.proof

def tailOrdinals := conj (mem 95 82) (conj (mem 27 82) (conj (mem 90 82)
  (conj (ordAt 95) (conj (ordAt 27) (ordAt 90)))))

def seedOrdinals : Rule seed tailOrdinals := by
  have h : Seq [seed] seed := Seq.top
  have a : Seq [seed] last := h.second.second.second.second
  have o : Seq [seed] (ordAt 82) := h.second.first.first.first
  have t : Seq [seed] (transitive 82) := Alpha.convert o.first (by decide +kernel)
  have u : Seq [seed] (mem 90 82) := ⟨LowerStage.upperIndex⟩
  have v : Seq [seed] (imp (mem 27 90) (mem 27 82)) :=
    ((t.inst 90 (by decide)).mp u).inst 27 (by decide)
  have g := v.mp a.second.second.second.second.first
  have w : Seq [seed] (imp (mem 95 27) (mem 95 82)) :=
    ((t.inst 27 (by decide)).mp g).inst 95 (by decide)
  have c := w.mp a.second.second.second.first
  have d := (Seq.mp.liftTree ordDown).mp o
  have p : Seq [seed] (ordAt 95) := (d.inst 95 (by decide +kernel)).mp c
  have q : Seq [seed] (ordAt 27) := (d.inst 27 (by decide +kernel)).mp g
  have r : Seq [seed] (ordAt 90) := (d.inst 90 (by decide +kernel)).mp u
  exact (Seq.pair c (Seq.pair g (Seq.pair u (Seq.pair p (Seq.pair q r))))).intro.proof

#print axioms seedOrdinals
end LTF.C.Hilbert.C2.Geometry

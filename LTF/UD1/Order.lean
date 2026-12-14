import LTF.UD1.Bounds

/-! Comparability of two arbitrary natural ordinals in the pure calculus. -/
namespace LTF.UD1.Order
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def comparable (i j : Nat) := imp (neg (mem i j)) (imp (neg (mem j i)) (eq i j))
def atNat (i : Nat) := all 123 (imp (naturalAt 123) (comparable i 123))

private def bottom : Tree (Induction.base (atNat 0)) := by
  let Γ := [neg (mem 123 4),neg (mem 4 123),naturalAt 123,vacuous 4]
  have h : Seq Γ (naturalAt 123) := Seq.top.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak.weak
  have b : Seq Γ (imp (naturalAt 123) (OrbitCover.interval 123)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 123 (by decide)
  have t : Seq Γ (imp (vacuous 4) (le 4 123)) := (b.mp h).first.inst 4 (by decide)
  have e := (t.mp v).mp (Seq.top.weak : Seq Γ (neg (mem 4 123)))
  have u := Seq.gen 123 e.intro.intro.intro (fresh (by decide))
  exact Tree.generalize 4 u.intro.proof

private def context := [neg (mem 123 5),neg (mem 5 123),naturalAt 123,
  succAt 4 5,atNat 4]

private def earlier : Seq context (mem 4 123) := by
  have s : Seq context (succAt 4 5) := Seq.top.weak.weak.weak
  have h : Seq context (atNat 4) := Seq.top.weak.weak.weak.weak
  have n : Seq context (neg (mem 123 5)) := Seq.top
  have a := h.spec.mp (Seq.top.weak.weak : Seq context (naturalAt 123))
  have w : Seq context (iff (mem 123 5) (le 123 4)) := s.inst 123 (by decide)
  have b : Seq context (neg (mem 123 4)) :=
    Seq.deny (w.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))) n.weak
  have t : Seq context (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have c := t.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have u : Seq (neg (mem 4 123)::context) (eq 4 123) := (a.weak.mp Seq.top).mp b.weak
  exact Seq.raa (eqMove u c.weak rfl) n.weak

private def rise : Tree (Induction.step (atNat 0)) := by
  have h : Seq context (naturalAt 123) := Seq.top.weak.weak
  have b : Seq context (imp (naturalAt 123) (OrbitCover.interval 123)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 123 (by decide)
  have c : Seq context (imp (mem 4 123) (imp (succAt 4 5) (le 5 123))) :=
    ((b.mp h).second.inst 4 (by decide)).inst 5 (by decide)
  have d := ((c.mp earlier).mp Seq.top.weak.weak.weak).mp Seq.top.weak
  have y := Seq.gen 123 d.intro.intro.intro (fresh (by decide))
  have t := Seq.gen 5 y.intro (fresh (by decide))
  exact Tree.generalize 4 t.intro.proof

def trichotomy : Tree (Induction.result (atNat 0)) :=
  ((Induction.unrestricted (atNat 0) ⟨by decide,by decide,by decide,by decide⟩).mp bottom).mp rise

def residues : Rule (conj (naturalAt 70) (conj (mem 122 70) (mem 123 70)))
    (comparable 122 123) := by
  let H := conj (naturalAt 70) (conj (mem 122 70) (mem 123 70))
  have h : Seq [H] H := Seq.top
  have w : Seq [H] (imp (naturalAt 70) (down 70)) :=
    (Seq.mp.liftTree membersNatural).inst 70 (by decide)
  have a : Seq [H] (imp (mem 122 70) (naturalAt 122)) := (w.mp h.first).inst 122 (by decide)
  have b : Seq [H] (imp (mem 123 70) (naturalAt 123)) := (w.mp h.first).inst 123 (by decide)
  have u : Seq [H] (imp (naturalAt 122) (atNat 122)) :=
    (Seq.mp.liftTree trichotomy).inst 122 (by decide)
  exact ((u.mp (a.mp h.second.first)).spec.mp (b.mp h.second.second)).intro.proof

def quotients : Rule (conj (OpenB.read (B.ArithGraph.natural (160 : Fin 161))) (nat 146)) (comparable 160 146) := by
  let h := conj (OpenB.read (B.ArithGraph.natural (160 : Fin 161))) (nat 146)
  have v : Seq [h] h := Seq.top
  have t : Seq [h] (imp (naturalAt 160) (atNat 160)) :=
    (Seq.mp.liftTree trichotomy).inst 160 (by decide)
  have a : Seq [h] (naturalAt 160) := Alpha.convert v.first (by decide)
  have b : Seq [h] (naturalAt 146) := Alpha.convert v.second (by decide)
  have w : Seq [h] (imp (naturalAt 146) (comparable 160 146)) :=
    (t.mp a).inst 146 (by decide)
  exact (w.mp b).intro.proof

#print axioms trichotomy
#print axioms residues
#print axioms quotients

end LTF.UD1.Order

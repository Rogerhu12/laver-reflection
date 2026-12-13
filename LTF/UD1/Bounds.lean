import LTF.UD1.Increment

/-! Strict monotonicity of a single step, including its positivity.
Only membership in a natural ordinal is assumed for the smaller input. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def naturalAt (i : Nat) := inductiveAtZero.change 0 i
def down (i : Nat) := all 120 (imp (mem 120 i) (naturalAt 120))

private def bottom : Tree (Induction.base (down 0)) := by
  have n : Seq [vacuous 4] (neg (mem 120 4)) := (Seq.top (p:=vacuous 4)).inst 120 (by decide)
  have u : Seq [mem 120 4,vacuous 4] (naturalAt 120) := Seq.boom Seq.top n.weak
  exact Tree.generalize 4 (Seq.gen 120 u.intro (fresh (by decide))).intro.proof

private def rise : Tree (Induction.onNaturals (down 0)) := by
  let Γ := [neg (naturalAt 120),mem 120 5,succAt 4 5,down 4,naturalAt 4]
  have h : Seq Γ (down 4) := Seq.top.weak.weak.weak
  have a : Seq Γ (naturalAt 4) := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (neg (naturalAt 120)) := Seq.top
  have t : Seq Γ (succAt 4 5) := Seq.top.weak.weak
  have s : Seq Γ (iff (mem 120 5) (le 120 4)) := t.inst 120 (by decide)
  have b : Seq Γ (neg (mem 120 4)) := Seq.deny (h.spec.weak.mp Seq.top) n.weak
  have e := (s.first.mp (Seq.top.weak : Seq Γ (mem 120 5))).mp b
  have r : Seq Γ (neg (naturalAt 4)) := eqMove e n (by decide)
  have d := Seq.gen 120 (Seq.raa a r).intro (fresh (by decide))
  have f := Seq.gen 5 d.intro (fresh (by decide))
  exact Tree.generalize 4 f.intro.intro.proof

def membersNatural : Tree (Induction.result (down 0)) :=
  Tree.mp (Tree.mp (Induction.guardedProof (down 0)
    ⟨by decide,by decide,by decide,by decide⟩) bottom) rise

def raised (i j k : Nat) := conj (succAt i j) (conj (pos j) (mem j k))
def advanceBelow (i j : Nat) := all 120 (imp (mem 120 i) (ex 121 (raised 120 121 j)))

private def riseCtx := [succAt 120 121,mem 120 4,succAt 4 5,naturalAt 4]

private def strict : Seq riseCtx (mem 121 5) := by
  have n : Seq riseCtx (naturalAt 4) := Seq.top.weak.weak.weak
  have t : Seq riseCtx (succAt 4 5) := Seq.top.weak.weak
  have s : Seq riseCtx (iff (mem 121 5) (le 121 4)) := t.inst 121 (by decide)
  have b : Seq riseCtx (imp (naturalAt 4) (OrbitCover.interval 4)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 4 (by decide)
  have r : Seq riseCtx (imp (mem 120 4) (imp (succAt 120 121) (le 121 4))) :=
    ((b.mp n).second.inst 120 (by decide)).inst 121 (by decide)
  exact s.second.mp ((r.mp Seq.top.weak).mp Seq.top)

private def positive : Seq riseCtx (pos 121) := by
  have n : Seq riseCtx (naturalAt 4) := Seq.top.weak.weak.weak
  have p : Seq riseCtx (imp (naturalAt 4) (down 4)) :=
    (Seq.mp.liftTree membersNatural).inst 4 (by decide)
  have b : Seq riseCtx (imp (naturalAt 120) (OrbitCover.interval 120)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 120 (by decide)
  have s : Seq riseCtx (succAt 120 121) := Seq.top
  have u : Seq riseCtx (iff (mem 157 121) (le 157 120)) := s.inst 157 (by decide)
  have l : Seq riseCtx (imp (vacuous 157) (le 157 120)) :=
    (b.mp ((p.mp n).spec.mp Seq.top.weak)).first.inst 157 (by decide)
  have z : Seq riseCtx (ex 157 (vacuous 157)) := Alpha.convert (Seq.ax .empty) (by decide)
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  exact Seq.witness 157 (Seq.pair Seq.top (u.second.weak.mp (l.weak.mp Seq.top)))

def stepBelow : Tree (imp (naturalAt 4) (imp (succAt 4 5) (advanceBelow 4 5))) := by
  let Γ := [mem 120 4,succAt 4 5,naturalAt 4]
  have h : Seq Γ (naturalAt 4) := Seq.top.weak.weak
  have p : Seq Γ (imp (naturalAt 4) (down 4)) :=
    (Seq.mp.liftTree membersNatural).inst 4 (by decide)
  have s : Seq Γ (imp (naturalAt 120) (ex 5 (succAt 120 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 120 (by decide)
  have e : Seq Γ (ex 121 (succAt 120 121)) :=
    Alpha.convert (s.mp ((p.mp h).spec.mp Seq.top)) (by decide)
  have d : Seq Γ (ex 121 (raised 120 121 5)) :=
    Seq.obtainEx e (Seq.witness 121 (Seq.pair Seq.top (Seq.pair positive strict)))
      (fresh (by decide)) (by decide)
  exact (Seq.gen 120 d.intro (fresh (by decide))).intro.intro.proof

end LTF.UD1

import LTF.UP1.Extend

/-! Addition in a fixed register convention. Initializing and extending
the same finite recursion yields the graph of zero plus any natural. -/
namespace LTF.UP1.Add
open LTF LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural state)
open OpenB (read)

private theorem clearSlots {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def p := eq 152 162
private def r := succAt 163 164

def iteration (x i z : Nat) := ex 65 (state (eq x 162) r 65 i z)

def initial : Rule (conj (vacuous 4) (conj (natural 180) (eq 152 180))) (iteration 152 4 180) := by
  let t := conj (vacuous 4) (conj (natural 180) (eq 152 180))
  have h : Seq [t] t := Seq.top
  have q : Seq [t] (all 162 (imp (eq 162 180) p)) := by
    apply Seq.gen 162 _ (clearSlots (by decide))
    apply Seq.intro
    let Γ := [neg p,eq 162 180,t]
    have e : Seq Γ (eq 162 180) := Seq.top.weak
    have n : Seq Γ (neg p) := Seq.top
    exact Seq.raa h.second.second.weak.weak (eqMove e n (by decide))
  have d := Tree.generalize 156 (Tree.generalize 111
    (Append.base p r (by constructor <;> first | rfl | decide)))
  have b : Seq [t] (imp (conj (vacuous 4) (conj (natural 180) (all 162 (imp (eq 162 180) p))))
      (iteration 152 4 180)) :=
    ((Seq.mp.liftTree d).inst 4 (by decide)).inst 180 (by decide)
  exact (b.mp (Seq.pair h.first (Seq.pair h.second.first q))).intro.proof

private def advanceInput := conj (natural 4) (conj (succAt 4 5)
  (conj (natural 181) (conj (succAt 180 181) (iteration 152 4 180))))

def advance : Rule advanceInput (iteration 152 5 181) := by
  have h : Seq [advanceInput] advanceInput := Seq.top
  let a := all 163 (all 164 (imp (eq 163 180) (imp (eq 164 181) r)))
  have l : Seq [advanceInput] a := by
    apply Seq.gen 163 _ (clearSlots (by decide))
    apply Seq.gen 164 _ (clearSlots (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [neg r,eq 164 181,eq 163 180,advanceInput]
    have n : Seq Γ (neg r) := Seq.top
    have x : Seq Γ (eq 163 180) := Seq.top.weak.weak
    have y : Seq Γ (eq 164 181) := Seq.top.weak
    have k : Seq Γ (neg (succAt 180 164)) := eqMove x n (by decide)
    exact Seq.raa h.second.second.second.first.weak.weak.weak (eqMove y k (by decide))
  let w := ex 60 (state p r 60 4 180)
  have b : Seq [advanceInput] w := by
    apply Seq.obtainEx h.second.second.second.second _ (clearSlots (by decide)) (by decide)
    let Γ := [state p r 65 4 180,advanceInput]
    have u : Seq Γ (state p r 65 4 180) := Seq.top
    apply Seq.deny u.weak
    let t := all 60 (neg (state p r 60 4 180))
    exact (Seq.top : Seq (t::Γ) t).inst 65 (by decide)
  have d := Tree.generalize 156 (Tree.generalize 155 (Tree.generalize 111
    (Tree.generalize 113 (Append.append p r (by constructor <;> first | rfl | decide)))))
  have k : Seq [advanceInput] (imp (conj (natural 4) (conj (succAt 4 5)
      (conj (natural 181) (conj a w)))) (iteration 152 5 181)) :=
    ((((Seq.mp.liftTree d).inst 4 (by decide)).inst 5 (by decide)).inst 181
      (by decide)).inst 180 (by decide)
  exact (k.mp (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair l b))))).intro.proof

private def diagonal (i : Nat) := iteration 152 i i

private def diagonalBase : Rule (vacuous 152) (Induction.base (diagonal 0)) := by
  let Γ := [vacuous 4,vacuous 152]
  have e : Seq Γ (imp (vacuous 152) (imp (vacuous 4) (eq 152 4))) :=
    (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 152 (by decide)
  have a : Seq Γ (imp (conj (vacuous 4) (conj (natural 4) (eq 152 4))) (diagonal 4)) :=
    (Seq.mp.liftTree (Tree.generalize 180 initial)).inst 4 (by decide)
  have n : Seq Γ (natural 4) := (Seq.mp.liftTree Induction.natBase).spec.mp Seq.top
  have d := a.mp (Seq.pair Seq.top (Seq.pair n ((e.mp Seq.top.weak).mp Seq.top)))
  exact (Seq.gen 4 d.intro (clearSlots (by decide))).intro.proof

private def diagonalStep : Tree (Induction.onNaturals (diagonal 0)) := by
  let Γ := [succAt 4 5,diagonal 4,natural 4]
  have n : Seq Γ (natural 4) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top
  have k := ((Seq.mp.liftTree Induction.natStep).spec.mp n).spec.mp s
  have a : Seq Γ (imp (conj (natural 4) (conj (succAt 4 5)
      (conj (natural 5) (conj (succAt 4 5) (diagonal 4))))) (diagonal 5)) :=
    ((Seq.mp.liftTree (Tree.generalize 180 (Tree.generalize 181 advance))).inst 4
      (by decide)).inst 5 (by decide)
  have d := a.mp (Seq.pair n (Seq.pair s (Seq.pair k (Seq.pair s Seq.top.weak))))
  exact Tree.generalize 4 (Seq.gen 5 d.intro (clearSlots (by decide))).intro.intro.proof

def diagonalResult : Rule (conj (vacuous 152) (natural 113)) (iteration 152 113 113) := by
  let t := conj (vacuous 152) (natural 113)
  have h : Seq [t] t := Seq.top
  have b := (Seq.mp.liftTree diagonalBase).mp h.first
  have k := Induction.guardedProof (diagonal 0) ⟨by decide,by decide,by decide,by decide⟩
  have a : Seq [t] (imp (natural 113) (diagonal 113)) :=
    (((Seq.mp.liftTree k).mp b).mp (Seq.mp.liftTree diagonalStep)).inst 113 (by decide)
  exact (a.mp h.second).intro.proof

private def flatten {x y z : Formula} :
    Rule (ex 65 (conj (conj x y) z)) (ex 65 (conj x (conj y z))) := by
  have h : Seq [conj (conj x y) z] (conj (conj x y) z) := Seq.top
  exact Stage.liftEx 65 (Seq.pair h.first.first (Seq.pair h.first.second h.second)).intro.proof

def zeroLeft : Rule (conj (vacuous 156) (natural 113))
    (read (B.ArithGraph.addition (156 : Fin 160) 113 113)) := by
  let t := conj (vacuous 156) (natural 113)
  have h : Seq [t] t := Seq.top
  have u : Seq [t] (imp t (iteration 156 113 113)) :=
    (Seq.mp.liftTree (Tree.generalize 152 diagonalResult)).inst 156 (by decide)
  have k : Seq [t] (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have f := (Seq.mp.liftTree flatten).mp (u.mp h)
  have d : Seq [t] (read (B.ArithGraph.addition (156 : Fin 160) 113 113)) :=
    convert (Seq.pair (k.mp h.first) (Seq.pair h.second f)) (by decide)
  exact d.intro.proof

end LTF.UP1.Add

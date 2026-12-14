import LTF.UP1.Shift
import LTF.UP1.PowerStep
import LTF.UP1.ZeroPower
import LTF.UP1.Live

/-! Propagation of lower bounds in the actual arithmetic graph language. -/
namespace LTF.UP1.Threshold
open LTF LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open LTF.UP1.Add (iteration)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

/-- Keep the reductions of renamed arithmetic formulas separate from
elaboration of the surrounding Hilbert deduction. -/
def recast {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) : Seq Γ q :=
  e ▸ d

def atValue (u : Fin 160) (d : Nat) (x : Fin 160) :=
  conj (nat x) (conj (pow2 u x) (le x.val d))
def reaches (u : Fin 160) (d : Nat) := ex 130 (atValue u d 130)

private def transitiveBound : Rule (conj (natural 111) (conj (le 117 122) (le 122 111)))
    (le 117 111) := by
  let p := conj (natural 111) (conj (le 117 122) (le 122 111))
  let Γ := [neg (eq 117 111),neg (mem 117 111),p]
  have h : Seq Γ p := Seq.top.weak.weak
  have n : Seq Γ (neg (mem 117 111)) := Seq.top.weak
  have z : Seq Γ (neg (eq 117 111)) := Seq.top
  have a : Seq Γ (mem 122 111) := by
    apply Seq.raa _ z.weak
    have u : Seq (neg (mem 122 111)::Γ) (le 117 111) :=
      eqMove (h.second.second.weak.mp Seq.top) h.second.first.weak (by decide)
    exact u.mp n.weak
  have t : Seq Γ (imp (natural 111) (transitive 111)) :=
    (Seq.mp.liftTree Row.ordinal).inst 111 (by decide)
  have b : Seq Γ (imp (mem 117 122) (mem 117 111)) :=
    (((t.mp h.first).inst 122 (by decide)).mp a).inst 117 (by decide)
  have e := h.second.first.mp (Seq.deny (b.weak.mp Seq.top) n.weak)
  have k : Seq Γ (neg (mem 122 111)) := eqMove e n (by decide)
  exact (Seq.raa a k).intro.intro.proof

def advanceData := conj (natural 156) (conj (succAt 156 155)
  (conj (natural 111) (conj (natural 121) (conj (twice 121 122)
    (conj (le 122 111) (reaches 156 121))))))
private def sum := conj (nat 117) (conj (twice 130 117) (le 117 122))
private def ctx := [sum,atValue 156 121 130,advanceData]

private def liftPower : Seq ctx (reaches 155 111) := by
  have h : Seq ctx advanceData := Seq.top.weak.weak
  have v : Seq ctx (atValue 156 121 130) := Seq.top.weak
  have y : Seq ctx sum := Seq.top
  have u : Seq ctx (imp (conj (conj (natural 156) (conj (succAt 156 155)
      (conj (natural 130) (conj (natural 117) (twice 130 117))))) (pow2 156 130))
      (pow2 155 117)) :=
    recast (((Seq.mp.liftTree (Tree.generalize 113 (Tree.generalize 111 PowerStep.step))).inst 130
      (by decide +kernel)).inst 117 (by decide +kernel)) (by decide +kernel)
  have a := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair v.first (Seq.pair y.first y.second.first)))
  have b := u.mp (Seq.pair a v.second.first)
  have l := (Seq.mp.liftTree transitiveBound).mp
    (Seq.pair h.second.second.first (Seq.pair y.second.second h.second.second.second.second.second.first))
  have k : Seq ctx (atValue 155 111 117) := Seq.pair y.first (Seq.pair b l)
  apply Seq.deny k.weak
  let q := all 130 (neg (atValue 155 111 130))
  exact recast ((Seq.top : Seq (q::ctx) q).inst 117 (by decide +kernel)) (by decide +kernel)

def advance : Rule advanceData (reaches 155 111) := by
  have h : Seq [advanceData] advanceData := Seq.top
  have x := h.second.second.second
  have m : Seq [advanceData] (imp (conj (nat 130) (conj (nat 121)
      (conj (le 130 121) (twice 121 122)))) (ex 117 sum)) :=
    recast (((Seq.mp.liftTree (Tree.generalize 113 (Tree.generalize 111 Double.monotoneNatural))).inst
      130 (by decide +kernel)).inst 122 (by decide +kernel)) (by decide +kernel)
  have d : Seq [advanceData] (reaches 155 111) := by
    apply Seq.obtainEx x.second.second.second _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [atValue 156 121 130,advanceData]
    have v : Seq Γ (atValue 156 121 130) := Seq.top
    have t := m.weak.mp (Seq.pair v.first
      (Seq.pair x.first.weak (Seq.pair v.second.second x.second.first.weak)))
    exact Seq.obtainEx t liftPower (fresh (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

private def numbers := conj (vacuous 156) (conj (succAt 156 155) (succAt 155 157))
private def naturals := conj (natural 156) (conj (natural 155) (natural 157))

private def numeralData : Rule numbers naturals := by
  have h : Seq [numbers] numbers := Seq.top
  have b : Seq [numbers] (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have n := b.mp h.first
  have a : Seq [numbers] (imp (succAt 156 155) (natural 155)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 156 (by decide)).mp n).inst 155 (by decide)
  have u := a.mp h.second.first
  have c : Seq [numbers] (imp (succAt 155 157) (natural 157)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 155 (by decide)).mp u).inst 157 (by decide)
  exact (Seq.pair n (Seq.pair u (c.mp h.second.second))).intro.proof

private def two : Rule numbers (twice 155 157) := by
  have h : Seq [numbers] numbers := Seq.top
  have n := (Seq.mp.liftTree numeralData).mp h
  have b := Tree.generalize 4 (Tree.generalize 152 (Tree.generalize 180 Add.initial))
  have a : Seq [numbers] (imp (conj (vacuous 156) (conj (natural 155) (eq 155 155)))
      (iteration 155 156 155)) :=
    recast ((((Seq.mp.liftTree b).inst 156 (by decide +kernel)).inst 155 (by decide +kernel)).inst 155
      (by decide +kernel)) (by decide +kernel)
  have z := a.mp (Seq.pair h.first (Seq.pair n.second.first (Seq.ax (.refl 155))))
  have j := Tree.generalize 4 (Tree.generalize 5 (Tree.generalize 152
    (Tree.generalize 180 (Tree.generalize 181 Add.advance))))
  have k : Seq [numbers] (imp (conj (natural 156) (conj (succAt 156 155)
      (conj (natural 157) (conj (succAt 155 157) (iteration 155 156 155))))) (iteration 155 155 157)) :=
    recast ((((((Seq.mp.liftTree j).inst 156 (by decide +kernel)).inst 155 (by decide +kernel)).inst 155
      (by decide +kernel)).inst 155 (by decide +kernel)).inst 157 (by decide +kernel)) (by decide +kernel)
  have v := k.mp (Seq.pair n.first (Seq.pair h.second.first
    (Seq.pair n.second.second (Seq.pair h.second.second z))))
  have w := (Seq.mp.liftTree Double.flatten).mp v
  have r : Seq [numbers] (twice 155 157) :=
    convert (Seq.pair n.second.first (Seq.pair n.second.first w)) (by decide)
  exact r.intro.proof

private def powerOne : Rule numbers (pow2 155 157) := by
  have h : Seq [numbers] numbers := Seq.top
  have n := (Seq.mp.liftTree numeralData).mp h
  have b : Seq [numbers] (imp (conj (vacuous 156) (succAt 156 155)) (pow2 156 155)) :=
    recast ((Seq.mp.liftTree (Tree.generalize 111 ZeroPower.build)).inst 155
      (by decide +kernel)) (by decide +kernel)
  have z := b.mp (Seq.pair h.first h.second.first)
  have u : Seq [numbers] (imp (conj (conj (natural 156) (conj (succAt 156 155)
      (conj (natural 155) (conj (natural 157) (twice 155 157))))) (pow2 156 155))
      (pow2 155 157)) :=
    recast (((Seq.mp.liftTree (Tree.generalize 113 (Tree.generalize 111 PowerStep.step))).inst 155
      (by decide +kernel)).inst 157 (by decide +kernel)) (by decide +kernel)
  have t := (Seq.mp.liftTree two).mp h
  have a := Seq.pair n.first (Seq.pair h.second.first
    (Seq.pair n.second.first (Seq.pair n.second.second t)))
  exact (u.mp (Seq.pair a z)).intro.proof

def baseData := conj (natural 111) (conj (nontrivial 111)
  (conj (vacuous 156) (succAt 156 155)))

def base : Rule baseData (reaches 155 111) := by
  have h : Seq [baseData] baseData := Seq.top
  have a : Seq [baseData] (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have k : Seq [baseData] (imp (succAt 156 155) (natural 155)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 156 (by decide)).mp
      (a.mp h.second.second.first)).inst 155 (by decide)
  have b : Seq [baseData] (imp (natural 155) (ex 5 (succAt 155 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 155 (by decide)
  have y : Seq [baseData] (ex 157 (succAt 155 157)) :=
    convert (b.mp (k.mp h.second.second.second)) (by decide)
  have d : Seq [baseData] (reaches 155 111) := by
    apply Seq.obtainEx y _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [succAt 155 157,baseData]
    have p : Seq Γ numbers := Seq.pair h.second.second.first.weak
      (Seq.pair h.second.second.second.weak Seq.top)
    have t := (Seq.mp.liftTree powerOne).mp p
    have l := (Seq.mp.liftTree Live.twoLe).mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak p))
    have n := ((Seq.mp.liftTree numeralData).mp p).second.second
    have v : Seq Γ (atValue 155 111 157) := Seq.pair n (Seq.pair t l)
    apply Seq.deny v.weak
    let q := all 130 (neg (atValue 155 111 130))
    exact recast ((Seq.top : Seq (q::Γ) q).inst 157 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

end LTF.UP1.Threshold

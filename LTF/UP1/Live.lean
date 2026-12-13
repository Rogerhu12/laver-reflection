import LTF.UP1.Append

/-! Nontriviality and the lower bound of two for surviving images.
All indices, including the predecessor of the outer threshold, are
obtained inside the set-theoretic derivation. -/
namespace LTF.UP1.Live
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open Descent (I edge)
open Stage (g)
open Orbit (Q)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def prior (i : Nat) := ex 115 (conj (natural 115) (succAt 115 i))
private def splitAt (i : Nat) := imp (neg (vacuous i)) (prior i)

def predecessor : Rule (conj (natural 0) (neg (vacuous 0)))
    (ex 115 (conj (natural 115) (succAt 115 0))) := by
  have z : Tree (Induction.base (splitAt 0)) := by
    have b : Seq [vacuous 4] (splitAt 4) := Seq.intro (Seq.boom Seq.top.weak Seq.top)
    exact Tree.generalize 4 b.intro.proof
  have s : Tree (Induction.onNaturals (splitAt 0)) := by
    let Γ := [succAt 4 5,splitAt 4,natural 4]
    have n : Seq Γ (natural 4) := Seq.top.weak.weak
    have w : Seq Γ (succAt 4 5) := Seq.top
    have t : Seq Γ (prior 5) := by
      let a := all 115 (neg (conj (natural 115) (succAt 115 5)))
      apply Seq.deny (Seq.pair n w).weak
      exact (Seq.top : Seq (a::Γ) a).inst 4 (by decide)
    have u : Seq Γ (splitAt 5) := t.weak.intro
    exact Tree.generalize 4 (Seq.gen 5 u.intro (fresh (by decide))).intro.intro.proof
  let a := conj (natural 0) (neg (vacuous 0))
  have h : Seq [a] a := Seq.top
  let d := Induction.guardedProof (splitAt 0) ⟨by decide,by decide,by decide,by decide⟩
  have p := (Seq.mp.liftTree (Tree.mp (Tree.mp d z) s)).spec.mp h.first
  exact (p.mp h.second).intro.proof

private def inside : Rule (conj (vacuous 156) (pos 154)) (mem 156 154) := by
  let a := conj (vacuous 156) (pos 154)
  have h : Seq [a] a := Seq.top
  let b := conj (vacuous 157) (mem 157 154)
  have x : Seq [b,a] b := Seq.top
  let t := Tree.generalize 8 (Tree.generalize 4 emptyUnique)
  have k : Seq [b,a] (imp (vacuous 157) (imp (vacuous 156) (eq 157 156))) :=
    ((Seq.mp.liftTree t).inst 157 (by decide)).inst 156 (by decide)
  have u : Seq [b,a] (mem 156 154) := eqMove ((k.mp x.first).mp h.first.weak) x.second rfl
  exact (Seq.obtainEx h.second u (fresh (by decide)) (by decide)).intro.proof

private def two := conj (natural 111) (conj (nontrivial 111)
  (conj (vacuous 156) (conj (succAt 156 155) (succAt 155 157))))

def twoLe : Rule (conj (natural 111) (conj (nontrivial 111)
    (conj (vacuous 156) (conj (succAt 156 155) (succAt 155 157))))) (le 157 111) := by
  let a := conj (mem 154 111) (pos 154)
  let Γ := [a,two]
  have h : Seq [two] two := Seq.top
  have d : Seq Γ a := Seq.top
  have z := (h.second.second.first.weak (q:=a))
  have m := (Seq.mp.liftTree inside).mp (Seq.pair z d.second)
  have t : Seq Γ (imp (natural 111) (transitive 111)) :=
    (Seq.mp.liftTree transitiveNatural).inst 111 (by decide)
  have u : Seq Γ (imp (mem 154 111) (all 2 (imp (mem 2 154) (mem 2 111)))) :=
    (t.mp h.first.weak).inst 154 (by decide)
  have v : Seq Γ (imp (mem 156 154) (mem 156 111)) := (u.mp d.first).inst 156 (by decide)
  have k : Seq Γ (imp (natural 111) (OrbitCover.interval 111)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 111 (by decide)
  have r := (k.mp h.first.weak).second
  have b : Seq Γ (imp (mem 156 111) (imp (succAt 156 155) (le 155 111))) :=
    (r.inst 156 (by decide)).inst 155 (by decide)
  have c : Seq Γ (imp (mem 155 111) (imp (succAt 155 157) (le 157 111))) :=
    (r.inst 155 (by decide)).inst 157 (by decide)
  have i : Seq Γ (mem 155 111) := by
    let Δ := neg (mem 155 111)::Γ
    have s : Seq Γ (succAt 156 155) := h.second.second.second.first.weak
    have e : Seq Δ (eq 155 111) := ((b.mp (v.mp m)).mp s).weak.mp Seq.top
    have w : Seq Δ (succAt 156 111) := eqMove e s.weak (by decide)
    have l : Seq Δ (iff (mem 154 111) (le 154 156)) := w.inst 154 (by decide)
    have n : Seq Δ (neg (mem 154 156)) := z.weak.inst 154 (by decide)
    have g := (l.first.mp d.first.weak).mp n
    have y : Seq Δ (mem 156 156) := eqMove g m.weak rfl
    exact Seq.raa y (z.weak.inst 156 (by decide))
  have w := (c.mp i).mp h.second.second.second.second.weak
  exact (Seq.obtainEx h.second.first w (fresh (by decide)) (by decide)).intro.proof

private def saved := conj (edge Right.P 116 114)
  (conj (edge 110 g 114) (neg (eq 114 I)))
private def datum := conj Reduction.data (liveImage 116 110 111)

private def generator : Rule datum (neg (edge 110 g I)) := by
  let a := conj (onOrbit 101) (conj (edge 110 g 101)
    (all 102 (imp (edge 110 g 102) (eq 101 102))))
  have h : Seq [datum] datum := Seq.top
  have u : Seq [datum] (imp (onOrbit g) (ex 101 a)) :=
    h.second.first.first.first.inst g (by decide)
  have b := u.mp ((Seq.mp.liftTree OrbitClosure.generator).mp h.first)
  let Γ := [edge 110 g I,a,saved,datum]
  have x : Seq Γ a := Seq.top.weak
  have y : Seq Γ saved := Seq.top.weak.weak
  have l : Seq Γ (imp (edge 110 g 114) (eq 101 114)) := x.second.second.inst 114 (by decide)
  have r : Seq Γ (imp (edge 110 g I) (eq 101 I)) := x.second.second.inst I (by decide)
  have t : Seq Γ (eq 114 I) := eqMove (l.mp y.second.first) (r.mp Seq.top) rfl
  have d := Seq.deny t y.second.second
  have q := Seq.obtainEx b.weak d (fresh (by decide)) (by decide)
  exact (Seq.obtainEx h.second.second q (fresh (by decide)) (by decide)).intro.proof

private def index := conj (succAt 150 111) (edge Q 150 152)
private def value := conj (left 111 152) (edge 110 152 I)
private def ctx := [index,value,datum]

private def chooseQ : Seq [value,datum] (ex 150 index) := by
  have d : Seq [value,datum] datum := Seq.top.weak
  have x : Seq [value,datum] value := Seq.top
  have z : Seq [value,datum] (neg (vacuous 111)) := by
    apply Seq.obtainEx d.second.first.second.second.first _ (fresh (by decide)) (by decide)
    let a := conj (vacuous 157) (mem 157 111)
    have t : Seq [a,value,datum] a := Seq.top
    apply Seq.deny t.second.weak
    exact (Seq.top : Seq [vacuous 111,a,value,datum] (vacuous 111)).inst 157 (by decide)
  exact x.first.mp (Seq.deny Seq.top.first z.weak)

private def nonempty : Seq ctx (neg (vacuous 150)) := by
  have x : Seq ctx index := Seq.top
  have v : Seq ctx value := Seq.top.weak
  have h : Seq ctx datum := Seq.top.weak.weak
  have d : Seq ctx Stage.origin := h.first.second.second.second.first.first.second.second
  have a : Seq ctx (imp (vacuous 150)
      (conj (edge Q 150 g) (conj (all 15 (imp (edge Q 150 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 150 15) (eq 15 g)))))) := d.inst 150 (by decide)
  have u : Seq (vacuous 150::ctx) (imp (edge Q 150 152) (eq 152 g)) :=
    (a.weak.mp Seq.top).second.first.inst 152 (by decide)
  have t : Seq (vacuous 150::ctx) (edge 110 g I) :=
    eqMove (u.mp x.second.weak) v.second.weak (by decide)
  exact Seq.deny t ((Seq.mp.liftTree generator).mp h.weak)

private def typed : Seq ctx (natural 150) := by
  have x : Seq ctx index := Seq.top
  have h : Seq ctx datum := Seq.top.weak.weak
  have i : Seq ctx Orbit.indices := h.first.second.second.second.first.second.first
  have t : Seq ctx (iff (natural 150) (ex 3 (edge Q 150 3))) := i.inst 150 (by decide)
  apply t.second.mp
  apply Seq.deny x.second.weak
  let a := all 3 (neg (edge Q 150 3))
  exact (Seq.top : Seq (a::ctx) a).inst 152 (by decide)

def positive : Rule (conj (natural 150) (neg (vacuous 150))) (pos 150) := by
  let a := conj (natural 150) (neg (vacuous 150))
  have h : Seq [a] a := Seq.top
  have u : Seq [a] (imp (natural 150) (OrbitCover.interval 150)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 150 (by decide)
  have b : Seq [a] (imp (vacuous 0) (le 0 150)) := (u.mp h.first).first.inst 0 (by decide)
  have e : Seq [a] (ex 0 (vacuous 0)) := Seq.ax .empty
  have z : Seq [vacuous 0,a] (vacuous 0) := Seq.top
  have m : Seq [vacuous 0,a] (mem 0 150) := by
    have y : Seq [neg (mem 0 150),vacuous 0,a] (vacuous 150) :=
      eqMove ((b.weak.mp z).weak.mp Seq.top) z.weak (by decide)
    exact Seq.raa y h.second.weak.weak
  have t : Seq [vacuous 0,a] (pos 150) := by
    apply Seq.deny (Seq.pair z m).weak
    let p := all 157 (neg (conj (vacuous 157) (mem 157 150)))
    exact (Seq.top : Seq [p,vacuous 0,a] p).inst 0 (by decide)
  exact (Seq.obtainEx e t (fresh (by decide)) (by decide)).intro.proof

def nontrivialImage : Rule (conj Reduction.data (liveImage 116 110 111))
    (nontrivial 111) := by
  have h : Seq [datum] datum := Seq.top
  have x : Seq ctx index := Seq.top
  have s : Seq ctx (iff (mem 150 111) (le 150 150)) := x.first.inst 150 (by decide)
  have m := s.second.mp (Seq.intro (Seq.ax (.refl 150)))
  have z := (Seq.mp.liftTree positive).mp (Seq.pair typed nonempty)
  have d : Seq ctx (nontrivial 111) := by
    let a := all 154 (neg (conj (mem 154 111) (pos 154)))
    apply Seq.deny (Seq.pair m z).weak
    exact (Seq.top : Seq (a::ctx) a).inst 150 (by decide)
  have w := Seq.obtainEx chooseQ d (fresh (by decide)) (by decide)
  exact (Seq.obtainEx h.second.first.second.second.second.first w
    (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1.Live

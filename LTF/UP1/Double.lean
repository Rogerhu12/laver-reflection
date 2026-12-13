import LTF.UP1.Order
import LTF.UP1.ZeroLeft

/-! A simultaneous induction for monotonicity of doubling. While
following the larger iteration we extend the smaller graph up to its
own final index and then retain that graph until the larger endpoint. -/
namespace LTF.UP1.Double
open LTF LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural state)
open EntryCanon (query)
open LTF.UP1.Add (iteration)
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def larger := state (eq 121 162) (succAt 163 164) 60 121 111
private def input := conj (natural 113) (conj (natural 121) (conj (le 113 121) larger))
private def smaller (i b d : Nat) := conj (natural d)
  (conj (iteration 113 i d) (le d b))
private def boundedAt (i b : Nat) := ex 180 (smaller i b 180)
private def active (i b : Nat) := imp (le i 113) (boundedAt i b)
private def doneAt (i b : Nat) := imp (le 113 i) (boundedAt 113 b)
private def point (i b : Nat) := conj (natural b) (conj (active i b) (doneAt i b))
private def test (i : Nat) := imp (le i 121) (all 90 (imp (query 60 i 90) (point i 90)))

private def entry0 := conj (vacuous 161) (conj (query 60 161 162) (eq 121 162))
private def start := ex 161 (ex 162 entry0)
private def startAt : Rule (conj start (vacuous 4)) (query 60 4 121) := by
  let p := conj start (vacuous 4)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (query 60 4 121) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [entry0,ex 162 entry0,p]
    have v : Seq Γ entry0 := Seq.top
    have k : Seq Γ (imp (vacuous 161) (imp (vacuous 4) (eq 161 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 161 (by decide)
    have e := (k.mp v.first).mp h.second.weak.weak
    have a : Seq Γ (query 60 4 162) := eqMove e v.second.first (by decide)
    exact eqMove (reverse v.second.second) a (by decide)
  exact d.intro.proof

private def slot := conj (query 60 4 40) (Append.single 60 4 40)
private def baseCtx := [query 60 4 90,le 4 121,vacuous 4,input]

private def baseValue : Seq baseCtx (eq 121 90) := by
  have h : Seq baseCtx input := Seq.top.weak.weak.weak
  have w := h.second.second.second
  have a : Seq baseCtx (imp (le 4 121) (ex 40 slot)) := w.first.second.inst 4 (by decide)
  have t := (Seq.mp.liftTree startAt).mp (Seq.pair w.second.first
    (Seq.top.weak.weak : Seq baseCtx (vacuous 4)))
  apply Seq.obtainEx (a.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
  let Γ := slot::baseCtx
  have s : Seq Γ slot := Seq.top
  have u : Seq Γ (imp (query 60 4 121) (eq 121 40)) := s.second.inst 121 (by decide)
  have v : Seq Γ (imp (query 60 4 90) (eq 90 40)) := s.second.inst 90 (by decide)
  exact eqMove (reverse (v.mp Seq.top.weak)) (u.mp t.weak) (by decide)

private def baseBound : Seq baseCtx (boundedAt 4 90) := by
  have h : Seq baseCtx input := Seq.top.weak.weak.weak
  have u : Seq baseCtx (imp (conj (vacuous 4) (conj (natural 113) (eq 113 113)))
      (iteration 113 4 113)) :=
    ((Seq.mp.liftTree (Tree.generalize 152 (Tree.generalize 180 Add.initial))).inst 113
      (by decide)).inst 113 (by decide)
  have w := u.mp (Seq.pair Seq.top.weak.weak (Seq.pair h.first (Seq.ax (.refl 113))))
  have m : Seq baseCtx (le 113 90) := eqMove baseValue h.second.second.first (by decide)
  have d : Seq baseCtx (smaller 4 90 113) := Seq.pair h.first (Seq.pair w m)
  apply Seq.deny d.weak
  let p := all 180 (neg (smaller 4 90 180))
  exact (Seq.top : Seq (p::baseCtx) p).inst 113 (by decide)

private def base : Rule input (Induction.base (test 0)) := by
  have h : Seq baseCtx input := Seq.top.weak.weak.weak
  have n : Seq baseCtx (natural 90) := by
    have r := eqMove baseValue h.second.first (by decide)
    exact r
  have z : Seq baseCtx (vacuous 4) := Seq.top.weak.weak
  have b : Seq baseCtx (doneAt 4 90) := by
    apply Seq.intro
    have u : Seq (le 113 4::baseCtx) (le 113 4) := Seq.top
    have e := u.mp (z.weak.inst 113 (by decide))
    exact eqMove (reverse e) baseBound.weak (by decide)
  have p : Seq baseCtx (point 4 90) :=
    Seq.pair n (Seq.pair baseBound.weak.intro b)
  have d : Seq [input] (Induction.base (test 0)) := by
    change Seq [input] (all 4 (imp (vacuous 4) (test 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 90 p.intro (fresh (by decide))
  exact d.intro.proof

def prior : Rule (conj (natural 113) (conj (succAt 4 5) (le 5 113))) (mem 4 113) := by
  let p := conj (natural 113) (conj (succAt 4 5) (le 5 113))
  have h : Seq [p] p := Seq.top
  have w : Seq [p] (iff (mem 4 5) (le 4 4)) := h.second.first.inst 4 (by decide)
  have m := w.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have t : Seq [p] (imp (natural 113) (transitive 113)) :=
    (Seq.mp.liftTree Row.ordinal).inst 113 (by decide)
  have tr : Seq [p] (imp (mem 5 113) (all 2 (imp (mem 2 5) (mem 2 113)))) :=
    (t.mp h.first).inst 5 (by decide)
  have r : Seq [p] (mem 4 113) := by
    let Γ := [neg (mem 4 113),p]
    have n : Seq Γ (neg (mem 4 113)) := Seq.top
    have k : Seq (mem 5 113::Γ) (imp (mem 4 5) (mem 4 113)) :=
      (tr.weak.weak.mp Seq.top).inst 4 (by decide)
    have e := h.second.second.weak.mp (Seq.deny (k.mp m.weak.weak) n.weak)
    have y : Seq Γ (mem 4 113) := eqMove e m.weak (by decide)
    exact Seq.raa y n
  exact r.intro.proof

private def go := conj (natural 4) (conj (succAt 4 5)
  (conj (natural 90) (conj (succAt 40 90) (boundedAt 4 40))))
private def extCtx := [succAt 180 181,smaller 4 40 180,go]

private def extend : Seq extCtx (smaller 5 90 181) := by
  have s : Seq extCtx (succAt 180 181) := Seq.top
  have m : Seq extCtx (smaller 4 40 180) := Seq.top.weak
  have h : Seq extCtx go := Seq.top.weak.weak
  have k : Seq extCtx (imp (succAt 180 181) (natural 181)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 180 (by decide)).mp m.first).inst 181 (by decide)
  have n := k.mp s
  have a : Seq extCtx (imp (conj (natural 4) (conj (succAt 4 5)
      (conj (natural 181) (conj (succAt 180 181) (iteration 113 4 180))))) (iteration 113 5 181)) :=
    (Seq.mp.liftTree (Tree.generalize 152 Add.advance)).inst 113 (by decide)
  have t := a.mp (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair n (Seq.pair s m.second.first))))
  have u : Seq extCtx (iff (mem 180 90) (le 180 40)) :=
    h.second.second.second.first.inst 180 (by decide)
  have v : Seq extCtx (imp (natural 90) (imp (succAt 180 181)
      (imp (mem 180 90) (le 181 90)))) :=
    (((Seq.mp.liftTree (Tree.generalize 0 (Tree.generalize 115 (Tree.generalize 116
      RowImage.successorBound)))).inst 90 (by decide)).inst 180 (by decide)).inst 181 (by decide)
  have l := ((v.mp h.second.second.first).mp s).mp (u.second.mp m.second.second)
  exact Seq.pair n (Seq.pair t l)

private def more : Rule go (boundedAt 5 90) := by
  have h : Seq [go] go := Seq.top
  have d : Seq [go] (boundedAt 5 90) := by
    apply Seq.obtainEx h.second.second.second.second _ (fresh (by decide)) (by decide)
    let Γ := [smaller 4 40 180,go]
    have m : Seq Γ (smaller 4 40 180) := Seq.top
    have t : Seq Γ (imp (natural 180) (ex 5 (succAt 180 5))) :=
      (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 180 (by decide)
    have a : Seq Γ (ex 181 (succAt 180 181)) := convert (t.mp m.first) (by decide)
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.deny extend.weak
    let q := all 180 (neg (smaller 5 90 180))
    exact (Seq.top : Seq (q::extCtx) q).inst 181 (by decide)
  exact d.intro.proof

private def advanceInput := conj (natural 113) (conj (natural 4) (conj (succAt 4 5)
  (conj (point 4 40) (succAt 40 90))))

private def nextNatural : Seq [advanceInput] (natural 90) := by
  have h : Seq [advanceInput] advanceInput := Seq.top
  have k : Seq [advanceInput] (imp (succAt 40 90) (natural 90)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 40 (by decide)).mp
      h.second.second.second.first.first).inst 90 (by decide)
  exact k.mp h.second.second.second.second

private def continueAt : Seq [advanceInput] (active 5 90) := by
  have h : Seq [advanceInput] advanceInput := Seq.top
  apply Seq.intro
  let Γ := [le 5 113,advanceInput]
  have m : Seq Γ (mem 4 113) := (Seq.mp.liftTree prior).mp
    (Seq.pair h.first.weak (Seq.pair h.second.second.first.weak Seq.top))
  have t := h.second.second.second.first.second.first.weak.mp (Seq.intro (Seq.boom m.weak Seq.top))
  exact (Seq.mp.liftTree more).mp (Seq.pair h.second.first.weak (Seq.pair h.second.second.first.weak
    (Seq.pair nextNatural.weak (Seq.pair h.second.second.second.second.weak t))))

private def retain : Seq [advanceInput] (imp (mem 113 5) (boundedAt 113 90)) := by
  have h : Seq [advanceInput] advanceInput := Seq.top
  have f : Seq [advanceInput] (iff (mem 113 5) (le 113 4)) :=
    h.second.second.first.inst 113 (by decide)
  apply Seq.intro
  have a : Seq [mem 113 5,advanceInput] (boundedAt 113 40) :=
    h.second.second.second.first.second.second.weak.mp (f.first.weak.mp Seq.top)
  apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
  let Γ := [smaller 113 40 180,mem 113 5,advanceInput]
  have w : Seq Γ (smaller 113 40 180) := Seq.top
  have u : Seq Γ (iff (mem 180 90) (le 180 40)) :=
    h.second.second.second.second.weak.weak.inst 180 (by decide)
  have m := u.second.mp w.second.second
  exact Seq.witness 180 (Seq.pair w.first (Seq.pair w.second.first (Seq.intro (Seq.boom m.weak Seq.top))))

private def runStep : Rule advanceInput (point 5 90) := by
  have b : Seq [advanceInput] (doneAt 5 90) := by
    apply Seq.intro
    let Γ := [neg (boundedAt 113 90),le 113 5,advanceInput]
    have n : Seq Γ (neg (boundedAt 113 90)) := Seq.top
    have u : Seq Γ (le 113 5) := Seq.top.weak
    have e := u.mp (Seq.deny (retain.weak.weak.weak.mp Seq.top) n.weak)
    have k := continueAt.weak.weak.mp (reverse e).weak.intro
    have v : Seq Γ (boundedAt 113 90) := eqMove (reverse e) k (by decide)
    exact Seq.raa v n
  exact (Seq.pair nextNatural (Seq.pair continueAt b)).intro.proof

private def ctx := [query 60 5 90,le 5 121,succAt 4 5,test 4,natural 4,input]
private def earlier : Seq ctx (mem 4 121) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have m : Seq ctx (imp (conj (natural 121) (conj (succAt 4 5) (le 5 121))) (mem 4 121)) :=
    (Seq.mp.liftTree (Tree.generalize 113 prior)).inst 121 (by decide)
  exact m.mp (Seq.pair h.second.first (Seq.pair Seq.top.weak.weak Seq.top.weak))

private def advanced : Seq (slot::ctx) (point 5 90) := by
  let Γ := slot::ctx
  have h : Seq Γ input := Seq.top.weak.weak.weak.weak.weak.weak
  have y : Seq Γ (query 60 5 90) := Seq.top.weak
  have a : Seq Γ slot := Seq.top
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have i : Seq Γ (test 4) := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (natural 4) := Seq.top.weak.weak.weak.weak.weak
  have e : Seq Γ (imp (query 60 4 40) (point 4 40)) :=
    (i.mp (Seq.intro (Seq.boom earlier.weak.weak Seq.top))).inst 40 (by decide)
  have w := h.second.second.second.second.second.first
  have t : Seq Γ (imp (succAt 4 5) (all 163 (imp (query 60 4 163)
      (all 164 (imp (query 60 5 164) (succAt 163 164)))))) :=
    ((w.inst 4 (by decide)).mp earlier.weak).inst 5 (by decide)
  have u : Seq Γ (imp (query 60 5 90) (succAt 40 90)) :=
    (((t.mp s).inst 40 (by decide)).mp a.first).inst 90 (by decide)
  exact (Seq.mp.liftTree runStep).mp
    (Seq.pair h.first (Seq.pair n (Seq.pair s (Seq.pair (e.mp a.first) (u.mp y)))))

private def step : Rule input (Induction.onNaturals (test 0)) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have a : Seq ctx (imp (le 4 121) (ex 40 slot)) :=
    h.second.second.second.first.second.inst 4 (by decide)
  have x := a.mp (Seq.intro (Seq.boom earlier.weak Seq.top))
  have r := Seq.obtainEx x advanced (fresh (by decide)) (by decide)
  have d : Seq [input] (Induction.onNaturals (test 0)) := by
    change Seq [input] (all 4 (imp (natural 4) (imp (test 4)
      (all 5 (imp (succAt 4 5) (test 5))))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 90 r.intro (fresh (by decide))
  exact d.intro.proof

private def calculate : Rule input (boundedAt 113 111) := by
  have h : Seq [input] input := Seq.top
  have b := (Seq.mp.liftTree base).mp h
  have k := (Seq.mp.liftTree step).mp h
  have i := Induction.guardedProof (test 0) ⟨by decide,by decide,by decide,by decide⟩
  have v : Seq [input] (imp (natural 121) (test 121)) :=
    (((Seq.mp.liftTree i).mp b).mp k).inst 121 (by decide)
  have z : Seq [input] (imp (query 60 121 111) (point 121 111)) :=
    ((v.mp h.second.first).mp (Seq.intro (Seq.ax (.refl 121)))).inst 111 (by decide)
  have w := z.mp h.second.second.second.second.second.second
  exact (w.second.second.mp h.second.second.first).intro.proof

def flatten {x y z : Formula} :
    Rule (ex 65 (conj (conj x y) z)) (ex 65 (conj x (conj y z))) := by
  have h : Seq [conj (conj x y) z] (conj (conj x y) z) := Seq.top
  exact Stage.liftEx 65 (Seq.pair h.first.first (Seq.pair h.first.second h.second)).intro.proof

private def group {x y z : Formula} :
    Rule (ex 160 (conj x (conj y z))) (ex 160 (conj (conj x y) z)) := by
  have h : Seq [conj x (conj y z)] (conj x (conj y z)) := Seq.top
  exact Stage.liftEx 160 (Seq.pair (Seq.pair h.first h.second.first) h.second.second).intro.proof

def boundedSum := ex 117 (conj (nat 117) (conj (twice 113 117) (le 117 111)))

private def finish : Rule input boundedSum := by
  have h : Seq [input] input := Seq.top
  have r : Seq [input] boundedSum := by
    apply Seq.obtainEx ((Seq.mp.liftTree calculate).mp h) _ (fresh (by decide)) (by decide)
    let Γ := [smaller 113 111 180,input]
    have v : Seq Γ (smaller 113 111 180) := Seq.top
    have f := (Seq.mp.liftTree flatten).mp v.second.first
    let p := conj (nat 117) (conj (twice 113 117) (le 117 111))
    have s : Seq Γ ((twice 113 117).change 117 180) :=
      convert (Seq.pair h.first.weak (Seq.pair h.first.weak f)) (by decide)
    apply Seq.deny (Seq.pair v.first (Seq.pair s v.second.second)).weak
    let q := all 117 (neg p)
    exact (Seq.top : Seq (q::Γ) q).inst 180 (by decide)
  exact r.intro.proof

def monotoneNatural : Rule (conj (nat 113) (conj (nat 121) (conj (le 113 121) (twice 121 111)))) boundedSum := by
  let p := conj (nat 113) (conj (nat 121) (conj (le 113 121) (twice 121 111)))
  have h : Seq [p] p := Seq.top
  have q := (Seq.mp.liftTree group).mp h.second.second.second.second.second
  have a : Seq [p] (ex 60 larger) := convert q (by decide)
  have s : Seq [larger,p] input :=
    Seq.pair h.first.weak (Seq.pair h.second.first.weak (Seq.pair h.second.second.first.weak Seq.top))
  have d := (Seq.mp.liftTree finish).mp s
  exact (Seq.obtainEx a d (fresh (by decide)) (by decide)).intro.proof

def monotone : Tree Shrink.monotone := by
  let p := conj (nat 113) (conj (nat 121) (conj (le 113 121) (twice 121 111)))
  let t := conj (nat 117) (conj (twice 113 117) (le 117 111))
  have h : Seq [p] p := Seq.top
  have a : Seq [t] t := Seq.top
  have k := Stage.liftEx 117 a.second.intro.proof
  exact ((Seq.mp.liftTree k).mp ((Seq.mp.liftTree monotoneNatural).mp h)).intro.proof

end LTF.UP1.Double

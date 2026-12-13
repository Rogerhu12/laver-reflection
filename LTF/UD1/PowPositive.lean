import LTF.UD1.MulPositive

/-! Every entry of a power history with positive base is positive.
The proof traverses the actual power graph and uses neither a total
exponentiation law nor a standard-number computation. -/
namespace LTF.UD1.PowPositive
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def graph := OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)
private def slot (i x : Fin 164) := OpenB.read (B.ArithGraph.entry (160 : Fin 164) i x)
private def initial (i x : Fin 163) := OpenB.read (B.ArithGraph.entry (160 : Fin 163) i x)
private def after (x : Fin 165) := OpenB.read (B.ArithGraph.entry (160 : Fin 165) 5 x)
private def oneAtStart := OpenB.read (B.ArithGraph.numeral 1 (162 : Fin 163))
private def seed := conj (vacuous 161) (conj (initial 161 162) oneAtStart)
private def start := ex 161 (ex 162 seed)
private def single := OpenB.read (B.ArithGraph.totalSingle (160 : Fin 161) 141)
private def steps := OpenB.read (B.ArithGraph.steps
  (fun w a b => B.ArithGraph.multiplication a w b) (140 : Fin 161) 141 160)
private def fields := conj (pos 140) (conj (naturalAt 141) (conj single (conj start steps)))
private def test (i : Fin 164) := imp (le i.val 141) (all 144 (imp (slot i 144) (pos 144)))

private def nonempty : Rule oneAtStart (pos 162) := by
  let Γ := [neg (pos 162),oneAtStart]
  have t : Seq Γ (all 0 (imp (vacuous 0) (neg (succAt 0 162)))) := by
    apply Seq.gen 0 _ (fresh (by decide +kernel))
    apply Seq.intro
    let Δ := succAt 0 162::vacuous 0::Γ
    have s : Seq Δ (iff (mem 0 162) (le 0 0)) :=
      (Seq.top (p:=succAt 0 162)).inst 0 (by decide +kernel)
    have z : Seq Δ (vacuous 0) := Seq.top.weak
    have k := s.second.mp (Seq.intro (Seq.ax (.refl 0)))
    have p : Seq Δ (pos 162) := by
      apply Seq.deny (Seq.pair z k).weak
      let u := all 157 (neg (conj (vacuous 157) (mem 157 162)))
      exact (Seq.top : Seq (u::Δ) u).inst 0 (by decide +kernel)
    exact Seq.deny p Seq.top.weak.weak
  exact (Seq.raa t Seq.top.weak).intro.proof

private def selected (x : Fin 163) := conj (initial 4 x)
  (all 163 (imp (slot 4 163) (eq 163 x.val)))
private def pick : Rule single (imp (le 4 141) (ex 146 (selected 146))) := by
  let Γ := [le 4 141,single]
  have a : Seq Γ single := Seq.top.weak
  have t : Seq Γ (imp (le 4 141) (ex 162 (selected 162))) := a.inst 4 (by decide +kernel)
  have f := Alpha.sound 140 (ex 162 (selected 162)) (ex 146 (selected 146)) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (t.mp Seq.top)).intro.intro.proof

private def baseCtx := [slot 4 144,le 4 141,vacuous 4,fields]

private def base : Rule fields (Induction.base (test 0)) := by
  have h : Seq baseCtx fields := Seq.top.weak.weak.weak
  have d := ((Seq.mp.liftTree pick).mp h.second.second.first).mp
    (Seq.top.weak : Seq baseCtx (le 4 141))
  have e : Seq baseCtx (pos 144) := by
    apply Seq.obtainEx d _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx h.second.second.second.first.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := seed::ex 162 seed::selected 146::baseCtx
    have k : Seq Γ seed := Seq.top
    have v : Seq Γ (selected 146) := Seq.top.weak.weak
    have u : Seq Γ (slot 4 144) := Seq.top.weak.weak.weak
    have z : Seq Γ (vacuous 4) := Seq.top.weak.weak.weak.weak.weak
    have r : Seq Γ (imp (vacuous 161) (imp (vacuous 4) (eq 161 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 161 (by decide +kernel)
    have a : Seq Γ (initial 4 162) := eqMove ((r.mp k.first).mp z) k.second.first (by decide +kernel)
    have b : Seq Γ (slot 4 162) := (Seq.mp.liftTree
      (Alpha.sound 140 (initial 4 162) (slot 4 162) (by decide +kernel))).mp a
    have m : Seq Γ (imp (slot 4 162) (eq 162 146)) := v.second.inst 162 (by decide +kernel)
    have n : Seq Γ (imp (slot 4 144) (eq 144 146)) := v.second.inst 144 (by decide +kernel)
    have l : Seq Γ (pos 146) :=
      eqMove (m.mp b) ((Seq.mp.liftTree nonempty).mp k.second.second) (by decide +kernel)
    have w : Seq (neg (pos 144)::Γ) (neg (pos 144)) := Seq.top
    exact Seq.raa l.weak (eqMove (n.mp u).weak w (by decide +kernel))
  have t := Seq.gen 144 e.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 t.intro.intro (fresh (by decide +kernel))).intro.proof

private def stepCtx := [slot 5 144,le 5 141,succAt 4 5,test 4,fields]

private def below : Seq stepCtx (mem 4 141) := by
  have h : Seq stepCtx fields := Seq.top.weak.weak.weak.weak
  have u : Seq stepCtx (le 5 141) := Seq.top.weak
  have s : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak
  have a : Seq stepCtx (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide +kernel)
  have m := a.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have p : Seq stepCtx (imp (naturalAt 141) (transitive 141)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 141 (by decide +kernel)
  have t : Seq stepCtx (imp (mem 5 141) (all 2 (imp (mem 2 5) (mem 2 141)))) :=
    (p.mp h.second.first).inst 5 (by decide +kernel)
  have k : Seq (mem 5 141::stepCtx) (imp (mem 4 5) (mem 4 141)) :=
    (t.weak.mp Seq.top).inst 4 (by decide +kernel)
  have b : Seq (neg (mem 4 141)::stepCtx) (neg (mem 5 141)) :=
    Seq.deny ((k.mp m.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have w : Seq (neg (mem 4 141)::stepCtx) (mem 4 141) := eqMove (u.weak.mp b) m.weak rfl
  exact Seq.raa w Seq.top

private def nextProduct (x y : Fin 165) :=
  OpenB.read (B.ArithGraph.multiplication x (140 : Fin 165) y)
private def nextLine (i : Fin 164) (j : Fin 165) := all 163 (imp (slot i 163)
  (all 164 (imp (OpenB.read (B.ArithGraph.entry (160 : Fin 165) j 164))
    (nextProduct 163 164))))

private def followAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def follow : Seq stepCtx (imp (slot 4 146) actual) := by
  have h : Seq stepCtx fields := Seq.top.weak.weak.weak.weak
  have s : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak
  have v : Seq stepCtx (slot 5 144) := Seq.top
  have a : Seq stepCtx (imp (mem 4 141) (all 162 (imp (succAt 4 162) (nextLine 4 162)))) :=
    followAt (h.second.second.second.second.inst 4 (by decide +kernel)) (by decide +kernel)
  have b : Seq stepCtx (imp (succAt 4 5) (nextLine 4 5)) :=
    followAt ((a.mp below).inst 5 (by decide +kernel)) (by decide +kernel)
  have c : Seq stepCtx (imp (slot 4 146)
      (all 164 (imp (after 164) (nextProduct 146 164)))) :=
    followAt ((b.mp s).inst 146 (by decide +kernel)) (by decide +kernel)
  have k : Seq (slot 4 146::stepCtx) (imp (after 144) actual) :=
    followAt ((c.weak.mp Seq.top).inst 144 (by decide +kernel)) (by decide +kernel)
  have r := Alpha.sound 140 (slot 5 144) (after 144) (by decide +kernel)
  exact (k.mp ((Seq.mp.liftTree r).mp v).weak).intro

private def step : Rule fields (Induction.step (test 0)) := by
  have h : Seq stepCtx fields := Seq.top.weak.weak.weak.weak
  have t : Seq stepCtx (test 4) := Seq.top.weak.weak.weak
  have l : Seq stepCtx (le 4 141) := Seq.intro (Seq.boom below.weak Seq.top)
  have p := ((Seq.mp.liftTree pick).mp h.second.second.first).mp l
  have s : Seq stepCtx (imp (slot 4 146) (pos 146)) := (t.mp l).inst 146 (by decide +kernel)
  have v : Seq stepCtx (pos 144) := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
    have e : Seq (selected 146::stepCtx) (selected 146) := Seq.top
    have d := Alpha.sound 140 (initial 4 146) (slot 4 146) (by decide +kernel)
    have m := (Seq.mp.liftTree d).mp e.first
    exact (Seq.mp.liftTree productStep).mp
      (Seq.pair (s.weak.mp m) (Seq.pair h.first.weak (follow.weak.mp m)))
  have r := Seq.gen 144 v.intro (fresh (by decide +kernel))
  have u := Seq.gen 5 r.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 u.intro (fresh (by decide +kernel))).intro.proof

private def through : Rule fields (Induction.result (test 0)) := by
  have a : Seq [fields] (Induction.base (test 0)) := ⟨base⟩
  have b : Seq [fields] (Induction.step (test 0)) := ⟨step⟩
  have d := Induction.proof (test 0) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree d).mp a).mp b).intro.proof

private def last := OpenB.read (B.ArithGraph.entry (160 : Fin 161) 141 142)
private def body := conj (OpenB.read (B.ArithGraph.pairsOnly (160 : Fin 161) 141))
  (conj single (conj start (conj steps last)))

def derive : Rule (conj (pos 140) graph) (pos 142) := by
  let u := conj (pos 140) graph
  have h : Seq [u] u := Seq.top
  have n : Seq [u] (naturalAt 141) := Alpha.convert h.second.second.first (by decide +kernel)
  have e : Seq [u] (ex 160 body) := h.second.second.second
  have d : Seq [u] (pos 142) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [body,u]
    have p : Seq Γ body := Seq.top
    have t := p.second
    have f : Seq Γ fields := Seq.pair h.first.weak (Seq.pair n.weak
      (Seq.pair t.first (Seq.pair t.second.first t.second.second.first)))
    have r : Seq Γ (imp (naturalAt 141) (test 141)) :=
      ((Seq.mp.liftTree through).mp f).inst 141 (by decide +kernel)
    have v : Seq Γ (le 141 141) := Seq.intro (Seq.ax (.refl 141))
    have a : Seq Γ (imp (slot 141 142) (pos 142)) :=
      ((r.mp n.weak).mp v).inst 142 (by decide +kernel)
    exact a.mp ((Seq.mp.liftTree (Alpha.sound 140 last (slot 141 142) (by decide +kernel))).mp
      t.second.second.second)
  exact d.intro.proof

#print axioms derive
end LTF.UD1.PowPositive

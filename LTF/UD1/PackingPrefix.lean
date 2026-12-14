import LTF.UD1.Digits

/-! D08. Induction on the number of positions written in radix d+1.
Only the current output code has the free name 2. For one successor
step the new code is held in 137, so comparisons of old and new cells
can be made before discharging either code. The induction variable 0
is bound only in the induction principle. The original parameter in
arithmetic is never specialized or substituted.
-/
namespace LTF.UD1.PackingPrefix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def address := ex 127 (conj
  (OpenB.read (B.ArithGraph.multiplication (70 : Fin 160) 120 127))
  (OpenB.read (B.ArithGraph.addition (121 : Fin 160) 127 128)))

def square := OpenB.read (B.ArithGraph.multiplication (70 : Fin 160) 70 135)
def extent := all 120 (all 121 (imp rowCol (ex 128 (conj address (mem 128 135)))))
def frame := ex 135 (conj (inductiveAtZero.change 0 135) (conj square extent))

def found := ex 122 (conj (mem 122 70) (conj Digits.product digit))
def cellsAt (p : Formula) := all 120 (all 121 (imp rowCol (all 128 (imp address p))))
def written (n : Nat) := cellsAt (imp (mem 128 n) found)

/-- A separate argument slot for exponentiation keeps 4 and 5 free
for the predecessor and successor in the induction scheme. -/
def power := OpenB.read (B.ArithGraph.exponentiation (134 : Fin 160) 139 136)
def limitAt (n : Nat) := ex 134 (ex 139 (ex 136 (conj (eq 139 n)
  (conj (succAt 70 134) (conj power (mem 2 136))))))
def sizedAt (n : Nat) := conj (inductiveAtZero.change 0 2) (limitAt n)
def dataAt (n : Nat) := conj (sizedAt n) (written n)
def state (n : Nat) := ex 2 (dataAt n)

def startCode := all 4 (imp (vacuous 4) (ex 2 (sizedAt 4)))
def newCell := found.change 2 137
def preserved := cellsAt (imp (mem 128 4) (imp found newCell))
def appended := cellsAt (imp (eq 128 4) newCell)
def update := conj ((sizedAt 5).change 2 137) (conj preserved appended)
def extendCode := all 4 (imp (inductiveAtZero.change 0 4)
  (all 5 (imp (succAt 4 5) (all 2 (imp (dataAt 4) (ex 137 update))))))

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

private theorem stateChange (n : Nat) : (state 0).change 0 n = state n := by
  have a := unchanged power 0 n (by decide)
  have b := unchanged address 0 n (by decide)
  have c := unchanged found 0 n (by decide)
  have d := unchanged (inductiveAtZero.change 0 2) 0 n (by decide)
  have e := unchanged (succAt 70 134) 0 n (by decide)
  have f := unchanged rowCol 0 n (by decide)
  simp [state,dataAt,sizedAt,limitAt,written,cellsAt,ex,conj,change,a,b,c,d,e,f]

private def emptyRows : Rule (vacuous 4) (written 4) := by
  have h : Seq [vacuous 4] (vacuous 4) := Seq.top
  have n : Seq [vacuous 4] (neg (mem 128 4)) := h.inst 128 (by decide)
  have v : Seq [vacuous 4] (written 4) := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 128 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.boom Seq.top n.weak.weak.weak
  exact v.intro.proof

def initial : Rule startCode (Induction.base (state 0)) := by
  simp only [Induction.base,stateChange]
  let Γ := [vacuous 4,startCode]
  have h : Seq Γ startCode := Seq.top.weak
  have v : Seq Γ (vacuous 4) := Seq.top
  have r := (Seq.mp.liftTree emptyRows).mp v
  have d : Seq Γ (state 4) := by
    apply Seq.obtainEx (h.spec.mp v) _ (fresh (by decide)) (by decide)
    exact Seq.witness 2 (Seq.pair Seq.top r.weak)
  exact (Seq.gen 4 d.intro (fresh (by decide))).intro.proof

private def inputs := conj (succAt 4 5) (conj (written 4) (conj preserved appended))

/-- Every previously represented cell survives. Every in-range
address in the successor is either an old address or the last one. -/
def advance : Rule inputs (cellsAt (imp (mem 128 5) newCell)) := by
  let Γ := [mem 128 5,address,rowCol,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have i : Seq Γ (mem 128 5) := Seq.top
  have a : Seq Γ address := Seq.top.weak
  have b : Seq Γ rowCol := Seq.top.weak.weak
  have w : Seq Γ (iff (mem 128 5) (imp (neg (mem 128 4)) (eq 128 4))) :=
    h.first.inst 128 (by decide)
  have old := (h.second.first.spec.spec.mp b).spec.mp a
  have kept := (h.second.second.first.spec.spec.mp b).spec.mp a
  have last := (h.second.second.second.spec.spec.mp b).spec.mp a
  have d : Seq Γ newCell := by
    have v : Seq (neg newCell::Γ) (neg (mem 128 4)) :=
      Seq.deny ((kept.weak.weak.mp Seq.top).mp (old.weak.weak.mp Seq.top)) Seq.top.weak
    exact Seq.raa (last.weak.mp ((w.first.mp i).weak.mp v)) Seq.top
  have k := Seq.gen 128 d.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 k.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def localInput := conj (succAt 4 5) (conj (written 4) update)
private def nextState : Rule localInput (state 5) := by
  have h : Seq [localInput] localInput := Seq.top
  have r := (Seq.mp.liftTree advance).mp
    (Seq.pair h.first (Seq.pair h.second.first h.second.second.second))
  have v : Seq [localInput] (state 5) := by
    apply Seq.deny (Seq.pair h.second.second.first r).weak
    have k : Seq [all 2 (neg (dataAt 5)),localInput] (all 2 (neg (dataAt 5))) := Seq.top
    exact k.inst 137 (by decide)
  exact v.intro.proof

def step : Rule extendCode (Induction.onNaturals (state 0)) := by
  simp only [Induction.onNaturals,stateChange]
  let N := inductiveAtZero.change 0 4
  let Γ := [succAt 4 5,state 4,N,extendCode]
  have h : Seq Γ extendCode := Seq.top.weak.weak.weak
  have n : Seq Γ N := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top
  have u := (h.spec.mp n).spec.mp s
  have d : Seq Γ (state 5) := by
    have e : Seq Γ (state 4) := Seq.top.weak
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have t : Seq (dataAt 4::Γ) (dataAt 4) := Seq.top
    apply Seq.obtainEx (u.spec.weak.mp t) _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree nextState).mp (Seq.pair s.weak.weak (Seq.pair t.second.weak Seq.top))
  have a := Seq.gen 5 d.intro (fresh (by decide))
  exact (Seq.gen 4 a.intro.intro (fresh (by decide))).intro.proof

private theorem inductionSlots : Induction.Clear (state 0) :=
  ⟨by decide,by decide,by decide,by decide⟩

def accumulate : Rule (conj startCode extendCode) (Induction.result (state 0)) := by
  have h : Seq [conj startCode extendCode] (conj startCode extendCode) := Seq.top
  have a := (Seq.mp.liftTree initial).mp h.first
  have b := (Seq.mp.liftTree step).mp h.second
  exact (((Seq.mp.liftTree (Induction.guardedProof _ inductionSlots)).mp a).mp b).intro.proof

def completeSquare : Rule (conj extent (written 135)) Digits.sparse := by
  let H := conj extent (written 135)
  have h : Seq [rowCol,H] H := Seq.top.weak
  have c : Seq [rowCol,H] rowCol := Seq.top
  have k := (h.second.spec.spec.mp c).spec
  have d : Seq [rowCol,H] found := by
    apply Seq.obtainEx (h.first.spec.spec.mp c) _ (fresh (by decide)) (by decide)
    have p : Seq [conj address (mem 128 135),rowCol,H] (conj address (mem 128 135)) := Seq.top
    exact (k.weak.mp p.first).mp p.second
  exact (Seq.gen 120 (Seq.gen 121 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def tailBody : Formula → Formula
  | all _ (imp _ q) => q
  | q => q

private def inner := tailBody (OpenB.read (B.ArithGraph.steps
    (fun w a b => B.ArithGraph.multiplication a w b) (134 : Fin 161) 139 160))
private def initGraph := OpenB.read (B.ArithGraph.starts
    (fun _ a => B.ArithGraph.numeral 1 a) (134 : Fin 161) 160)
private def pairs (y : Fin 161) := OpenB.read (B.ArithGraph.pairsOnly (160 : Fin 161) y)
private def single (y : Fin 161) := OpenB.read (B.ArithGraph.totalSingle (160 : Fin 161) y)
private def ending (y : Fin 161) := OpenB.read (B.ArithGraph.entry (160 : Fin 161) y 136)
private theorem partsChanged : (pairs 139).change 139 135 = pairs 135 := by rfl
private theorem singleChanged : (single 139).change 139 135 = single 135 := by rfl
private theorem endingChanged : (ending 139).change 139 135 = ending 135 := by rfl
private def powerBody (y : Fin 161) := ex 160
  (conj (pairs y) (conj (single y) (conj initGraph
    (conj (all 161 (imp (mem 161 y.val) inner)) (ending y)))))

private theorem insideChanged : inner.change 139 135 = inner :=
  unchanged inner 139 135 (by decide)
private theorem initChanged : initGraph.change 139 135 = initGraph :=
  unchanged initGraph 139 135 (by decide)

private theorem movedBody : (powerBody 139).change 139 135 = powerBody 135 := by
  change (ex 160 (conj (pairs 139) (conj (single 139) (conj initGraph
    (conj (all 161 (imp (mem 161 139) inner)) (ending 139)))))).change 139 135 =
    ex 160 (conj (pairs 135) (conj (single 135) (conj initGraph
      (conj (all 161 (imp (mem 161 135) inner)) (ending 135)))))
  simp [conj,ex,change,partsChanged,singleChanged,endingChanged,insideChanged,initChanged]

private def moveNat : Rule (conj (eq 139 135) (nat 139)) (nat 135) := by
  let H := conj (eq 139 135) (nat 139)
  have h : Seq [H] H := Seq.top
  have a : Seq [H] (inductiveAtZero.change 0 139) := Alpha.convert h.second (by decide)
  have b := eqMove h.first a (by decide)
  have v : Seq [H] (inductiveAtZero.change 0 135) := b
  have c : Seq [H] (nat 135) := Alpha.convert v (by decide)
  exact c.intro.proof

private def movePower {Γ : List Formula} (p : Seq Γ power) (e : Seq Γ (eq 139 135)) :
    Seq Γ (OpenB.read (B.ArithGraph.exponentiation (134 : Fin 160) 135 136)) := by
  have d : Seq Γ (powerBody 139) := p.second.second
  have t : Seq Γ (powerBody 135) := by
    rw [← movedBody]
    exact eqMove e d (by decide)
  have n := (Seq.mp.liftTree moveNat).mp (Seq.pair e p.second.first)
  exact Seq.pair p.first (Seq.pair n t)

private def cap := conj (eq 139 135)
  (conj (succAt 70 134) (conj power (mem 2 136)))

def inRange : Rule (conj square (limitAt 135)) small := by
  let H := conj square (limitAt 135)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] small := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [cap,ex 136 cap,ex 139 (ex 136 cap),H]
    have c : Seq Γ cap := Seq.top
    have e : Seq Γ (OpenB.read (B.ArithGraph.exponentiation (134 : Fin 160) 135 136)) :=
      movePower c.second.second.first c.first
    exact Seq.witness 134 (Seq.witness 135 (Seq.witness 136 (Seq.pair c.second.first
      (Seq.pair h.first.weak.weak.weak (Seq.pair e c.second.second.second)))))
  exact d.intro.proof

private def finishAt := conj (inductiveAtZero.change 0 135) (conj square extent)
private def conclude : Rule (conj finishAt (dataAt 135))
    (conj (inductiveAtZero.change 0 2) (conj small Digits.sparse)) := by
  let H := conj finishAt (dataAt 135)
  have h : Seq [H] H := Seq.top
  have r := (Seq.mp.liftTree inRange).mp (Seq.pair h.first.second.first h.second.first.second)
  have w := (Seq.mp.liftTree completeSquare).mp (Seq.pair h.first.second.second h.second.second)
  exact (Seq.pair h.second.first.first (Seq.pair r w)).intro.proof

theorem originalFree : arithmetic.occurs 2 = false := by decide

private def assembled := conj arithmetic (conj frame (Induction.result (state 0)))

/-- The existential slot is discharged *after* all the address
obligations, with exactly the product and power graphs from small. -/
def collect : Rule assembled (ex 2 Digits.initialCode) := by
  have h : Seq [assembled] assembled := Seq.top
  have r : Seq [assembled] (imp (inductiveAtZero.change 0 135) (state 135)) :=
    by
      have t := h.second.second.inst 135 (by decide)
      simp only [change,stateChange] at t
      exact t
  have d : Seq [assembled] (ex 2 Digits.initialCode) := by
    apply Seq.obtainEx h.second.first _ (fresh (by decide)) (by decide)
    have f : Seq [finishAt,assembled] finishAt := Seq.top
    apply Seq.obtainEx (r.weak.mp f.first) _ (fresh (by decide)) (by decide)
    have v := (Seq.mp.liftTree conclude).mp (Seq.pair f.weak Seq.top)
    exact Seq.witness 2 (Seq.pair h.first.weak.weak v)
  exact d.intro.proof

def digits (bounds : Rule arithmetic frame) (zeroCode : Rule arithmetic startCode)
    (extend : Rule arithmetic extendCode) : Rule arithmetic (ex 2 packed) :=
  Digits.digits (cut (keep (both bounds (cut (both zeroCode extend) accumulate))) collect)

#print axioms advance
#print axioms accumulate
#print axioms inRange
#print axioms completeSquare
#print axioms digits

end LTF.UD1.PackingPrefix

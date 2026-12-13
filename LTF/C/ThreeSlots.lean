import LTF.C.SyntaxTags

/-! The three-element domain for a test with three free variables.
The numeral and the three slot witnesses come from one successor chain. -/
namespace LTF.C.Hilbert.ThreeSlots
open Formula
open Statement (inductiveAtZero)

def distinct := conj (neg (eq 20 21)) (conj (neg (eq 20 22)) (neg (eq 21 22)))
def listed := all 35 (iff (mem 35 6)
  (imp (neg (eq 35 20)) (imp (neg (eq 35 21)) (eq 35 22))))
def three := conj distinct listed
def data := conj AtomicClause.num three
def result := ex 6 (ex 20 (ex 21 (ex 22 data)))

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def numeralOne := neg (all 20 (imp (vacuous 20) (neg (succAt 20 21))))
private def numeralTwo := neg (all 21 (imp numeralOne (neg (succAt 21 22))))
private def numeralThree := neg (all 22 (imp numeralTwo (neg (succAt 22 6))))

private def first := conj (vacuous 20) (succAt 20 21)
private def second := conj numeralOne (succAt 21 22)
private def third := conj numeralTwo (succAt 22 6)
private def ctx := [first,second,third,numeralThree]

private def unpack {Γ : List Formula} {i : Nat} {p q : Formula}
    (d : Seq Γ (neg (all i (imp p (neg q))))) : Seq Γ (ex i (conj p q)) := by
  let n := all i (neg (conj p q))
  have h : Seq [n] n := Seq.top
  have a : Seq [n] (imp p (neg q)) := Seq.dne h.spec
  have t := Seq.gen i a (by simp [Fresh,n,occurs])
  have u : Seq (n::Γ) (all i (imp p (neg q))) :=
    (Seq.mp.liftTree t.intro.proof).mp Seq.top
  exact Seq.deny u d.weak

private def emptySlot : Seq ctx (vacuous 20) := (Seq.top : Seq ctx first).first
private def oneSlot : Seq ctx (succAt 20 21) := (Seq.top : Seq ctx first).second
private def twoSlot : Seq ctx (succAt 21 22) := (Seq.top.weak : Seq ctx second).second
private def topSlot : Seq ctx (succAt 22 6) := (Seq.top.weak.weak : Seq ctx third).second

private def natural (i : Nat) := inductiveAtZero.change 0 i

private def isNatural : Seq ctx AtomicClause.num := by
  have b : Seq ctx (Induction.base inductiveAtZero) := Seq.mp.liftTree Induction.natBase
  have s : Seq ctx (Induction.step inductiveAtZero) := Seq.mp.liftTree Induction.natStep
  have z : Seq ctx (imp (vacuous 20) (natural 20)) := b.inst 20 (by decide)
  have a : Seq ctx (imp (natural 20) (all 5 (imp (succAt 20 5) (natural 5)))) :=
    s.inst 20 (by decide)
  have l : Seq ctx (imp (succAt 20 21) (natural 21)) :=
    (a.mp (z.mp emptySlot)).inst 21 (by decide)
  have c : Seq ctx (imp (natural 21) (all 5 (imp (succAt 21 5) (natural 5)))) :=
    s.inst 21 (by decide)
  have m : Seq ctx (imp (succAt 21 22) (natural 22)) :=
    (c.mp (l.mp oneSlot)).inst 22 (by decide)
  have e : Seq ctx (imp (natural 22) (all 5 (imp (succAt 22 5) (natural 5)))) :=
    s.inst 22 (by decide)
  have r : Seq ctx (imp (succAt 22 6) (natural 6)) :=
    (e.mp (m.mp twoSlot)).inst 6 (by decide)
  have n : Tree (imp (natural 6) AtomicClause.num) := Alpha.sound 56 _ _ (by decide)
  exact (Seq.mp.liftTree n).mp (r.mp topSlot)

private def different : Seq ctx distinct := by
  have s : Seq ctx (iff (mem 20 21) (imp (neg (mem 20 20)) (eq 20 20))) :=
    oneSlot.inst 20 (by decide)
  have t : Seq ctx (iff (mem 21 22) (imp (neg (mem 21 21)) (eq 21 21))) :=
    twoSlot.inst 21 (by decide)
  have a := s.second.mp (Seq.ax (.refl 20)).weak.intro
  have b := t.second.mp (Seq.ax (.refl 21)).weak.intro
  have x : Seq ctx (neg (eq 20 21)) := by
    have e : Seq (eq 20 21::ctx) (vacuous 21) :=
      eqMove (Seq.top : Seq (eq 20 21::ctx) (eq 20 21)) emptySlot.weak (by decide)
    exact Seq.deny a.weak (e.inst 20 (by decide))
  have y : Seq ctx (neg (eq 20 22)) := by
    have e : Seq (eq 20 22::ctx) (vacuous 22) :=
      eqMove (Seq.top : Seq (eq 20 22::ctx) (eq 20 22)) emptySlot.weak (by decide)
    exact Seq.deny b.weak (e.inst 21 (by decide))
  have n : Seq ctx (neg (eq 21 20)) := by
    have e : Seq (eq 21 20::ctx) (eq 21 20) := Seq.top
    have u : Seq (eq 21 20::ctx) (mem 20 20) := eqMove e a.weak (by decide)
    exact Seq.deny u (emptySlot.inst 20 (by decide)).weak
  have z : Seq ctx (neg (eq 21 22)) := by
    let Γ := eq 21 22::ctx
    have e : Seq Γ (eq 21 22) := Seq.top
    have u : Seq Γ (succAt 20 22) := eqMove e oneSlot.weak (by decide)
    have h : Seq Γ (iff (mem 21 22) (imp (neg (mem 21 20)) (eq 21 20))) :=
      u.inst 21 (by decide)
    exact Seq.deny ((h.first.mp b.weak).mp (emptySlot.inst 21 (by decide)).weak) n.weak
  exact Seq.pair x (Seq.pair y z)

private def oneTest : Seq ctx (iff (mem 35 21) (eq 35 20)) := by
  have d : Seq ctx (iff (mem 35 21) (imp (neg (mem 35 20)) (eq 35 20))) :=
    oneSlot.inst 35 (by decide)
  have n : Seq ctx (neg (mem 35 20)) := emptySlot.inst 35 (by decide)
  exact Seq.pair (Seq.intro ((d.first.weak.mp Seq.top).mp n.weak))
    (Seq.intro (d.second.weak.mp (Seq.intro Seq.top.weak)))

private def twoTest : Seq ctx (iff (mem 35 22)
    (imp (neg (eq 35 20)) (eq 35 21))) := by
  have t : Seq ctx (iff (mem 35 22) (imp (neg (mem 35 21)) (eq 35 21))) :=
    twoSlot.inst 35 (by decide)
  apply Seq.pair
  · apply Seq.intro
    apply Seq.intro
    have n : Seq (neg (eq 35 20)::mem 35 22::ctx) (neg (mem 35 21)) :=
      Seq.deny (oneTest.first.weak.weak.weak.mp Seq.top) Seq.top.weak
    exact (t.first.weak.weak.mp Seq.top.weak).mp n
  · apply Seq.intro
    apply t.second.weak.mp
    apply Seq.intro
    have n : Seq (neg (mem 35 21)::imp (neg (eq 35 20)) (eq 35 21)::ctx)
        (neg (eq 35 20)) :=
      Seq.deny (oneTest.second.weak.weak.weak.mp Seq.top) Seq.top.weak
    exact Seq.top.weak.mp n

private def lastTest := imp (neg (eq 35 20)) (imp (neg (eq 35 21)) (eq 35 22))

private def enumeration : Seq ctx listed := by
  have u : Seq ctx (iff (mem 35 6) (imp (neg (mem 35 22)) (eq 35 22))) :=
    topSlot.inst 35 (by decide)
  apply Seq.gen 35 _ (fr (by decide))
  apply Seq.pair
  · apply Seq.intro
    apply Seq.intro
    apply Seq.intro
    let Γ := neg (eq 35 21)::neg (eq 35 20)::mem 35 6::ctx
    have n : Seq Γ (neg (mem 35 22)) :=
      Seq.deny ((twoTest.first.weak.weak.weak.weak.mp Seq.top).mp Seq.top.weak.weak)
        Seq.top.weak
    exact (u.first.weak.weak.weak.mp Seq.top.weak.weak).mp n
  · apply Seq.intro
    apply u.second.weak.mp
    apply Seq.intro
    let Γ := neg (mem 35 22)::lastTest::ctx
    have p : Seq Γ lastTest := Seq.top.weak
    have a : Seq Γ (neg (eq 35 20)) :=
      Seq.deny (twoTest.second.weak.weak.weak.mp
        (Seq.intro (Seq.boom Seq.top.weak Seq.top))) Seq.top.weak
    have b : Seq Γ (neg (eq 35 21)) :=
      Seq.deny (twoTest.second.weak.weak.weak.mp (Seq.intro Seq.top.weak)) Seq.top.weak
    exact (p.mp a).mp b

def derive : Tree result := by
  have n : Seq [] (ex 6 numeralThree) :=
    Alpha.convert (Seq.mp.liftTree (SyntaxTags.labelExists 3)) (by decide +kernel)
  have d : Seq [] result := by
    apply Seq.obtainEx n _ (fr (by decide)) (by decide +kernel)
    have a : Seq [numeralThree] numeralThree := Seq.top
    apply Seq.obtainEx (unpack a) _ (fr (by decide)) (by decide +kernel)
    have b : Seq [third,numeralThree] third := Seq.top
    apply Seq.obtainEx (unpack b.first) _ (fr (by decide)) (by decide +kernel)
    have c : Seq [second,third,numeralThree] second := Seq.top
    apply Seq.obtainEx (unpack c.first) _ (fr (by decide)) (by decide +kernel)
    have t : Seq ctx data := Seq.pair isNatural (Seq.pair different enumeration)
    exact Seq.witness 6 (Seq.witness 20 (Seq.witness 21 (Seq.witness 22 t)))
  exact d.proof

def tape : Checked result := compile derive
#check tape
#print axioms tape

end LTF.C.Hilbert.ThreeSlots

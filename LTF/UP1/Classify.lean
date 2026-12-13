import LTF.UP1.ZeroPower

/-!
# Strong induction on image length

Induct on the assertion for a length together with all its predecessors.
The arithmetic successor obligation is isolated at the two actual lengths
in the halving assertion. In particular no injectivity is required of
either of the endomorphisms.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

namespace Classify

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def natural (i : Nat) := inductiveAtZero.change 0 i
private def lower (i : Nat) := all 154 (imp (mem 154 i) (natural 154))

/-- The domain test used below was obtained from the inductive-set
predicate, including for nonstandard indices. -/
def downward : Tree (Induction.result (lower 0)) := by
  have b : Seq [vacuous 4] (lower 4) := by
    have z : Seq [vacuous 4] (neg (mem 154 4)) :=
      (Seq.top : Seq [vacuous 4] (vacuous 4)).inst 154 (by decide)
    apply Seq.gen 154 _ (fresh (by decide))
    exact Seq.intro (Seq.boom Seq.top z.weak)
  have z : Tree (Induction.base (lower 0)) := Tree.generalize 4 b.intro.proof
  let Γ := [mem 154 5,succAt 4 5,lower 4,natural 4]
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have l : Seq Γ (lower 4) := Seq.top.weak.weak
  have h : Seq Γ (natural 4) := Seq.top.weak.weak.weak
  have a : Seq Γ (iff (mem 154 5) (le 154 4)) := s.inst 154 (by decide)
  have n : Seq (neg (natural 154)::Γ) (neg (mem 154 4)) :=
    Seq.deny (l.spec.weak.weak.mp Seq.top) Seq.top.weak
  have e := (a.first.mp (Seq.top : Seq Γ (mem 154 5))).weak.mp n
  have u : Seq (neg (natural 154)::Γ) (natural 154) :=
    eqMove (x:=4) (y:=154) (reverse e) h.weak (by decide)
  have d := Seq.gen 154 (Seq.raa u Seq.top).intro (fresh (by decide))
  have t : Tree (Induction.onNaturals (lower 0)) :=
    Tree.generalize 4 (Seq.gen 5 d.intro (fresh (by decide))).intro.intro.proof
  exact Tree.mp (Tree.mp (Induction.guardedProof (lower 0)
    ⟨by decide,by decide,by decide,by decide⟩) z) t

private def small := conj (nat 111) (conj (pos 111) (neg (nontrivial 111)))
private def zero := conj (vacuous 156) (mem 156 111)
private def ctx := [zero,small]

private def onlyZero : Seq (mem 154 111::ctx) (eq 154 156) := by
  let Γ := mem 154 111::ctx
  have x : Seq Γ (mem 154 111) := Seq.top
  have z : Seq Γ zero := Seq.top.weak
  have h : Seq Γ small := Seq.top.weak.weak
  have a : Seq Γ (imp (natural 111) (lower 111)) :=
    (Seq.mp.liftTree downward).inst 111 (by decide)
  have n : Seq Γ (natural 111) := Alpha.convert h.first (by decide)
  have b : Seq Γ (imp (natural 154) (OrbitCover.interval 154)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 154 (by decide)
  have l : Seq Γ (imp (vacuous 156) (le 156 154)) :=
    (b.mp ((a.mp n).spec.mp x)).first.inst 156 (by decide)
  have p : Seq (mem 156 154::Γ) (pos 154) := by
    let t := all 157 (neg (conj (vacuous 157) (mem 157 154)))
    have r : Seq (mem 156 154::Γ) (mem 156 154) := Seq.top
    apply Seq.deny (Seq.pair z.first.weak r).weak
    exact (Seq.top : Seq (t::mem 156 154::Γ) t).inst 156 (by decide)
  have k : Seq Γ (neg (mem 156 154)) :=
    Seq.deny (Seq.witness 154 (Seq.pair x.weak p)) h.second.second.weak
  exact reverse ((l.mp z.first).mp k)

private def firstSuccessor : Seq ctx (succAt 156 111) := by
  have z : Seq ctx zero := Seq.top
  have n : Seq ctx (neg (mem 154 156)) := z.first.inst 154 (by decide)
  have f : Seq (mem 154 111::ctx) (le 154 156) := onlyZero.weak.intro
  have e : Seq (le 154 156::ctx) (eq 154 156) := Seq.top.mp n.weak
  have b : Seq (le 154 156::ctx) (mem 154 111) := eqMove (reverse e) z.second.weak rfl
  have a := Seq.gen 154 (Seq.pair f.intro b.intro) (fresh (by decide))
  exact (Seq.gen 7 (a.inst 7 (by decide)) (fresh (by decide)))

def trivial : Rule small (dyadic 111) := by
  have h : Seq [small] small := Seq.top
  have e : Seq [small] (ex 156 zero) := Alpha.convert h.second.first (by decide)
  have z : Seq ctx zero := Seq.top
  have w := (Seq.mp.liftTree dyadicOne).mp (Seq.pair z.first firstSuccessor)
  exact (Seq.obtainEx e w (fresh (by decide)) (by decide)).intro.proof

private def good (i : Fin 160) := all 110 (imp (image 110 i) (dyadic i))
private def earlier (i : Nat) := all 113 (imp (mem 113 i) (good 113))
private def below (i : Fin 160) := conj (good i) (earlier i)
private def progressive := all 111 (imp (earlier 111) (good 111))

/-- Substitution does not traverse the multiplication test in the
kernel when neither argument of that test is being changed. -/
private theorem idle {x : Nat} (y : Nat) (p : Formula) (h : p.occurs x = false) :
    p.change x y = p := by
  induction p with
  | eq i j | mem i j =>
    simp [occurs] at h
    simp [change,Ne.symm h.1,Ne.symm h.2]
  | neg p ih => exact congrArg neg (ih h)
  | imp a b ha hb =>
    simp only [occurs,Bool.or_eq_false_iff] at h
    simp only [change,ha h.1,hb h.2]
  | all i p ih =>
    by_cases e : i = x
    · simp [change,e]
    · have w : p.occurs x = false := by simpa [occurs,Ne.symm e] using h
      simp [change,e,ih w]

private def inner := all 162 (imp (succAt 161 162)
  (all 163 (imp (OpenB.read (B.ArithGraph.entry (160 : Fin 164) 161 163))
    (all 164 (imp (OpenB.read (B.ArithGraph.entry (160 : Fin 165) 162 164))
      (OpenB.read (B.ArithGraph.multiplication (163 : Fin 165) 158 164)))))))

private def frame (i : Fin 160) (z : Fin 161) (t : Formula) :=
  conj (nat i) (ex 158 (conj (OpenB.read (B.ArithGraph.numeral 2 (158 : Fin 160)))
    (conj (nat 158) (conj (nat i) (ex 160
      (conj (OpenB.read (B.ArithGraph.pairsOnly (160 : Fin 161) i.castSucc))
        (conj (OpenB.read (B.ArithGraph.totalSingle (160 : Fin 161) i.castSucc))
          (conj (OpenB.read (B.ArithGraph.starts
            (fun _ a => B.ArithGraph.numeral 1 a) (158 : Fin 161) 160))
            (conj (all 161 (imp (mem 161 i.val) t))
              (OpenB.read (B.ArithGraph.entry (160 : Fin 161) i.castSucc z)))))))))))

private theorem g111to4 : (good 111).change 111 4 = good 4 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 111) (ex 156 (frame 156 111 t)))).change 111 4 =
        all 110 (imp (image 110 4) (ex 156 (frame 156 4 (t.change 111 4)))) := rfl
  have u := e inner
  rw [idle 4 inner (x:=111) (by decide)] at u
  exact u

private theorem e111to4 : (earlier 111).change 111 4 = earlier 4 := by
  have e (t : Formula) : (all 113 (imp (mem 113 111) t)).change 111 4 =
      all 113 (imp (mem 113 4) (t.change 111 4)) := rfl
  have u := e (good 113)
  rw [idle 4 (good 113) (x:=111) (by decide)] at u
  exact u

private theorem g111to5 : (good 111).change 111 5 = good 5 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 111) (ex 156 (frame 156 111 t)))).change 111 5 =
        all 110 (imp (image 110 5) (ex 156 (frame 156 5 (t.change 111 5)))) := rfl
  have u := e inner
  rw [idle 5 inner (x:=111) (by decide)] at u
  exact u

private theorem e111to5 : (earlier 111).change 111 5 = earlier 5 := by
  have e (t : Formula) : (all 113 (imp (mem 113 111) t)).change 111 5 =
      all 113 (imp (mem 113 5) (t.change 111 5)) := rfl
  have u := e (good 113)
  rw [idle 5 (good 113) (x:=111) (by decide)] at u
  exact u

private theorem g4to113 : (good 4).change 4 113 = good 113 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 4) (ex 156 (frame 156 4 t)))).change 4 113 =
        all 110 (imp (image 110 113) (ex 156 (frame 156 113 (t.change 4 113)))) := rfl
  have u := e inner
  rw [idle 113 inner (x:=4) (by decide)] at u
  exact u

private theorem g0to4 : (good 0).change 0 4 = good 4 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 0) (ex 156 (frame 156 0 t)))).change 0 4 =
        all 110 (imp (image 110 4) (ex 156 (frame 156 4 (t.change 0 4)))) := rfl
  have u := e inner
  rw [idle 4 inner (x:=0) (by decide)] at u
  exact u

private theorem e0to4 : (earlier 0).change 0 4 = earlier 4 := by
  have e (t : Formula) : (all 113 (imp (mem 113 0) t)).change 0 4 =
      all 113 (imp (mem 113 4) (t.change 0 4)) := rfl
  have u := e (good 113)
  rw [idle 4 (good 113) (x:=0) (by decide)] at u
  exact u

private theorem below4 : (below 0).change 0 4 = below 4 := by
  change conj ((good 0).change 0 4) ((earlier 0).change 0 4) = conj (good 4) (earlier 4)
  rw [g0to4,e0to4]

private theorem g0to5 : (good 0).change 0 5 = good 5 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 0) (ex 156 (frame 156 0 t)))).change 0 5 =
        all 110 (imp (image 110 5) (ex 156 (frame 156 5 (t.change 0 5)))) := rfl
  have u := e inner
  rw [idle 5 inner (x:=0) (by decide)] at u
  exact u

private theorem e0to5 : (earlier 0).change 0 5 = earlier 5 := by
  have e (t : Formula) : (all 113 (imp (mem 113 0) t)).change 0 5 =
      all 113 (imp (mem 113 5) (t.change 0 5)) := rfl
  have u := e (good 113)
  rw [idle 5 (good 113) (x:=0) (by decide)] at u
  exact u

private theorem below5 : (below 0).change 0 5 = below 5 := by
  change conj ((good 0).change 0 5) ((earlier 0).change 0 5) = conj (good 5) (earlier 5)
  rw [g0to5,e0to5]

private theorem g0to111 : (good 0).change 0 111 = good 111 := by
  have e (t : Formula) :
      (all 110 (imp (image 110 0) (ex 156 (frame 156 0 t)))).change 0 111 =
        all 110 (imp (image 110 111) (ex 156 (frame 156 111 (t.change 0 111)))) := rfl
  have u := e inner
  rw [idle 111 inner (x:=0) (by decide)] at u
  exact u

private theorem e0to111 : (earlier 0).change 0 111 = earlier 111 := by
  have e (t : Formula) : (all 113 (imp (mem 113 0) t)).change 0 111 =
      all 113 (imp (mem 113 111) (t.change 0 111)) := rfl
  have u := e (good 113)
  rw [idle 111 (good 113) (x:=0) (by decide)] at u
  exact u

private theorem below111 : (below 0).change 0 111 = below 111 := by
  change conj ((good 0).change 0 111) ((earlier 0).change 0 111) = conj (good 111) (earlier 111)
  rw [g0to111,e0to111]

private def inductionBase : Rule progressive (Induction.base (below 0)) := by
  change Rule progressive (all 4 (imp (vacuous 4) ((below 0).change 0 4)))
  rw [below4]
  have k : Seq [progressive] (imp (earlier 4) (good 4)) := by
    have u := (Seq.top : Seq [progressive] progressive).inst 4 (by decide)
    rw [Formula.change,e111to4,g111to4] at u
    exact u
  have b : Seq [vacuous 4,progressive] (earlier 4) := by
    have t : Seq [vacuous 4,progressive] (neg (mem 113 4)) :=
      (Seq.top : Seq [vacuous 4,progressive] (vacuous 4)).inst 113 (by decide)
    apply Seq.gen 113 _ (fresh (by decide))
    exact Seq.intro (Seq.boom Seq.top t.weak)
  have v := Seq.pair (k.weak.mp b) b
  exact (Seq.gen 4 v.intro (fresh (by decide))).intro.proof

private def extend : Rule progressive (Induction.step (below 0)) := by
  change Rule progressive (all 4 (imp ((below 0).change 0 4)
    (all 5 (imp (succAt 4 5) ((below 0).change 0 5)))))
  rw [below4,below5]
  let Γ := [mem 113 5,succAt 4 5,below 4,progressive]
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have h : Seq Γ (below 4) := Seq.top.weak.weak
  have a : Seq Γ (iff (mem 113 5) (le 113 4)) := s.inst 113 (by decide)
  have n : Seq (neg (good 113)::Γ) (neg (mem 113 4)) :=
    Seq.deny (h.second.spec.weak.weak.mp Seq.top) Seq.top.weak
  have e := (a.first.mp (Seq.top : Seq Γ (mem 113 5))).weak.mp n
  have u := eqMove (x:=4) (y:=113) (reverse e) h.first.weak (by decide)
  rw [g4to113] at u
  have d := Seq.gen 113 (Seq.raa u Seq.top).intro (fresh (by decide))
  have k : Seq [progressive] (imp (earlier 5) (good 5)) := by
    have w := (Seq.top : Seq [progressive] progressive).inst 5 (by decide)
    rw [Formula.change,e111to5,g111to5] at w
    exact w
  have v := Seq.pair (k.weak.weak.mp d) d
  have w := Seq.gen 5 v.intro (fresh (by decide))
  exact (Seq.gen 4 w.intro (fresh (by decide))).intro.proof

private def inductionTree : Rule progressive (Induction.result (below 0)) := by
  have h : Seq [progressive] progressive := Seq.top
  let p := Induction.unrestricted (below 0) ⟨by decide,by decide,by decide,by decide⟩
  have b := (Seq.mp.liftTree inductionBase).mp h
  have k := (Seq.mp.liftTree extend).mp h
  exact (((Seq.mp.liftTree p).mp b).mp k).intro.proof

private def finish : Rule progressive classified := by
  have h : Seq [progressive] progressive := Seq.top
  have u : Seq [progressive] (imp (natural 111) (below 111)) := by
    have w := ((Seq.mp.liftTree inductionTree).mp h).inst 111 (by decide)
    rw [Formula.change,below111] at w
    exact w
  have a : Seq [image 110 111,progressive] (image 110 111) := Seq.top
  have n : Seq [image 110 111,progressive] (natural 111) :=
    Alpha.convert a.second.first (by decide)
  have b := (u.weak.mp n).first.spec.mp a
  have c := Seq.gen 111 b.intro (fresh (by decide))
  exact (Seq.gen 110 c (fresh (by decide))).intro.proof

/-- A purely arithmetic graph obligation. The output slots are those of
the image lengths, and the addition predicate uses the same input twice. -/
def doubling := Rule (conj (nat 111) (conj (nat 113) (conj (pos 113) (twice 113 111))))
  (conj (mem 113 111) (imp (dyadic 113) (dyadic 111)))

private def smaller := conj (image 112 113) (twice 113 111)
private def test := [image 110 111,earlier 111,halves]

private def transfer (d : doubling) : Seq (smaller::test) (dyadic 111) := by
  let Γ := smaller::test
  have x : Seq Γ smaller := Seq.top
  have y : Seq Γ (image 110 111) := Seq.top.weak
  have h : Seq Γ (earlier 111) := Seq.top.weak.weak
  have a := (Seq.mp.liftTree d).mp (Seq.pair y.second.first
    (Seq.pair x.first.second.first (Seq.pair x.first.second.second.first x.second)))
  have b : Seq Γ (imp (image 112 113) (dyadic 113)) := (h.spec.mp a.first).inst 112 (by decide)
  exact a.second.mp (b.mp x.first)

private def progress (d : doubling) : Rule halves progressive := by
  have x : Seq test (image 110 111) := Seq.top
  have h : Seq test halves := Seq.top.weak.weak
  have t := h.spec.spec.mp x
  have b : Seq test (imp (ex 112 (ex 113 smaller)) (dyadic 111)) := by
    have r := (transfer d).intro
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact r.weak.weak.weak.mp Seq.top
  have n : Seq (neg (dyadic 111)::test) (neg (nontrivial 111)) :=
    Seq.deny (b.weak.weak.mp (t.weak.weak.mp Seq.top)) Seq.top.weak
  have a := (Seq.mp.liftTree trivial).mp
    (Seq.pair x.second.first.weak (Seq.pair x.second.second.first.weak n))
  have q := Seq.gen 110 (Seq.raa a Seq.top).intro (fresh (by decide))
  exact (Seq.gen 111 q.intro (fresh (by decide))).intro.proof

def fromDoubling (d : doubling) : Rule families classified := by
  have h : Seq [families] families := Seq.top
  exact ((Seq.mp.liftTree (cut (progress d) finish)).mp h.second.second).intro.proof

end Classify
end LTF.UP1

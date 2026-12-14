import LTF.C.Quantified

/-! Update one coordinate of an arbitrary set-coded assignment.
Keep the other entries and prove that the updated assignment has
exactly the original domain and the required range bound. -/
namespace LTF.C.Hilbert.C2.TupleUpdate
open Formula Ordered
open EntryCanon (query)
open AtomicClause (maps)
open Restriction (unordered)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def back (e : Seq Γ (eq i j)) (h : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

private def existsAt (v : Nat) (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) :
    Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def injAll : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
    (.generalize 34 Ordered.inject))))⟩

private def singleSet := unordered 46 45 45 7
private def pairSet := unordered 47 10 46 7
private def unionSet := all 7 (iff (mem 7 48) (ex 8 (conj (mem 8 47) (mem 7 8))))
private def cover := conj (all 36 (imp (mem 36 10) (mem 36 48))) (mem 45 48)
private def sets := [unionSet,pairSet,singleSet]

private def inside : Seq sets cover := by
  have u : Seq sets unionSet := Seq.top
  have b : Seq sets pairSet := Seq.top.weak
  have a : Seq sets singleSet := Seq.top.weak.weak
  have x := (b.inst 10 (by decide)).second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 10)) Seq.top))
  have y := (b.inst 46 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 46)))
  have z := (a.inst 45 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 45)))
  have h : Seq sets (ex 8 (conj (mem 8 47) (mem 45 8))) :=
    existsAt 46 (Seq.pair y z) (by decide)
  have d : Seq (mem 36 10::sets) (ex 8 (conj (mem 8 47) (mem 36 8))) :=
    existsAt 10 (Seq.pair x.weak Seq.top) (by decide)
  have k := (u.inst 36 (by decide)).second.weak.mp d
  exact Seq.pair (Seq.gen 36 k.intro (fresh (by decide))) ((u.inst 45 (by decide)).second.mp h)

private def ambient : Tree (ex 48 cover) := by
  have a : Seq [] (ex 2 (unordered 2 45 45 3)) :=
    ((Seq.ax .pair).inst 45 (by decide)).inst 45 (by decide)
  have b : Seq [singleSet] (ex 2 (unordered 2 10 46 3)) :=
    ((Seq.ax .pair).inst 10 (by decide)).inst 46 (by decide)
  have c : Seq [pairSet,singleSet] (ex 1 (all 2 (iff (mem 2 1)
      (ex 3 (conj (mem 3 47) (mem 2 3)))))) := (Seq.ax .union).inst 47 (by decide)
  have s : Seq [] (ex 46 singleSet) := Alpha.convert a (by decide)
  have t : Seq [singleSet] (ex 47 pairSet) := Alpha.convert b (by decide)
  have u : Seq [pairSet,singleSet] (ex 48 unionSet) := Alpha.convert c (by decide)
  have k : Seq [] (ex 48 cover) := by
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    exact Seq.witness 48 inside
  exact k.proof

private def newPair : Tree (ex 45 (op 45 30 31)) := by
  have a : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
    ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩
  have b : Seq [] (all 31 (all 32 (ex 45 (op 45 31 32)))) := Alpha.convert a (by decide)
  exact ((b.inst 30 (by decide)).inst 31 (by decide)).proof

private def keep (w : Nat) := imp (neg (eq w 45))
  (conj (mem w 10) (neg (ex 41 (op w 30 41))))
private def definition := all 0 (iff (mem 0 40) (conj (mem 0 48) (keep 0)))
private def separate : Tree (ex 40 definition) := by
  let a := keep 0
  let s := all a.domain (ex a.subset a.defining)
  have t : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation a))⟩
  have d : Seq [] (ex a.subset (all 0 (iff (mem 0 a.subset)
      (conj (mem 0 48) (keep 0))))) := t.inst 48 (by decide)
  exact (Alpha.convert d (q:=ex 40 definition) (by decide +kernel)).proof

private def oldInj : Seq [] (imp (op 16 36 37) (imp (op 16 30 41)
    (conj (eq 36 30) (eq 37 41)))) :=
  ((((injAll.inst 16 (by decide)).inst 36 (by decide)).inst 37 (by decide)).inst
    30 (by decide)).inst 41 (by decide)

private def newInj : Seq [] (imp (op 45 36 37) (imp (op 45 30 31)
    (conj (eq 36 30) (eq 37 31)))) :=
  ((((injAll.inst 45 (by decide)).inst 36 (by decide)).inst 37 (by decide)).inst
    30 (by decide)).inst 31 (by decide)

private def ctx := [definition,cover,op 45 30 31,mem 31 3,mem 30 6,maps 10 6 3]
private def graph : Seq ctx definition := Seq.top
private def bound : Seq ctx cover := Seq.top.weak
private def pair : Seq ctx (op 45 30 31) := Seq.top.weak.weak
private def valIn : Seq ctx (mem 31 3) := Seq.top.weak.weak.weak
private def idxIn : Seq ctx (mem 30 6) := Seq.top.weak.weak.weak.weak
private def original : Seq ctx (maps 10 6 3) := Seq.top.weak.weak.weak.weak.weak
private def test : Seq ctx (iff (mem 16 40) (conj (mem 16 48) (keep 16))) :=
  graph.inst 16 (by decide)

private def atIndex : Seq ctx (query 40 30 31) := by
  have h : Seq ctx (iff (mem 45 40) (conj (mem 45 48) (keep 45))) :=
    graph.inst 45 (by decide)
  have k : Seq ctx (keep 45) := Seq.intro (Seq.boom (Seq.ax (.refl 45)) Seq.top)
  exact existsAt 45 (Seq.pair (h.second.mp (Seq.pair bound.second k)) pair) (by decide)

private def well (w : Nat) := ex 37 (ex 38 (conj (mem 37 6) (op w 37 38)))
private def clean : Seq ctx (all 36 (imp (mem 36 40) (well 36))) := by
  have x : Seq ctx (ex 38 (conj (mem 30 6) (op 45 30 38))) :=
    existsAt 31 (Seq.pair idxIn pair) (by decide)
  have y : Seq ctx (well 45) := existsAt 30 x (by decide)
  have t : Seq ctx (iff (mem 36 40) (conj (mem 36 48) (keep 36))) :=
    graph.inst 36 (by decide)
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply branch (t.first.weak.mp Seq.top).second
  · exact back (p:=well 36) (i:=36) (j:=45) Seq.top y.weak.weak (by decide)
  · exact original.first.first.spec.weak.weak.mp Seq.top.first

private def off : Seq ctx (Quantified.off 10) := by
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.gen 37 _ (fresh (by decide +kernel))
  apply Seq.intro
  let a := conj (neg (eq 36 30)) (query 10 36 37)
  let t := conj (mem 16 10) (op 16 36 37)
  have h : Seq (a::ctx) a := Seq.top
  apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide)
  let Δ := t::a::ctx
  have b : Seq Δ t := Seq.top
  have z := (Seq.mp.liftTree oldInj.proof).mp b.second
  have v : Seq Δ (neg (ex 41 (op 16 30 41))) := by
    have d : Seq Δ (neg (op 16 30 41)) :=
      Seq.deny (z.weak.mp Seq.top).first h.first.weak.weak
    have k := Seq.gen 41 d (fresh (by decide +kernel))
    exact Seq.deny k.weak Seq.top
  have u : Seq Δ (keep 16) := Seq.intro (Seq.pair b.first v).weak
  have m := (bound.first.inst 16 (by decide)).weak.weak.mp b.first
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair m u)) b.second)

private def changed (x y : Nat) := conj (eq x 30) (eq y 31)
private def same (x y : Nat) := conj (neg (eq x 30)) (query 10 x y)
private def row (x y : Nat) := imp (neg (changed x y)) (same x y)

private def classify : Seq ctx (all 36 (all 37 (imp (query 40 36 37) (row 36 37)))) := by
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.gen 37 _ (fresh (by decide +kernel))
  apply Seq.intro
  let e := query 40 36 37
  let t := conj (mem 16 40) (op 16 36 37)
  have h : Seq (e::ctx) e := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
  let Δ := t::e::ctx
  have b : Seq Δ t := Seq.top
  apply branch (test.first.weak.weak.mp b.first).second
  · have z : Seq (eq 16 45::Δ) (op 45 36 37) := eqMove Seq.top b.second.weak (by decide)
    have d := ((Seq.mp.liftTree newInj.proof).mp z).mp pair.weak.weak.weak
    exact Seq.intro (Seq.boom d.weak Seq.top)
  · let c := conj (mem 16 10) (neg (ex 41 (op 16 30 41)))
    have a : Seq (c::Δ) c := Seq.top
    have q : Seq (c::Δ) (query 10 36 37) := Seq.witness 16 (Seq.pair a.first b.second.weak)
    have f : Seq (eq 36 30::c::Δ) (op 16 30 37) := eqMove Seq.top b.second.weak.weak (by decide)
    have w : Seq (eq 36 30::c::Δ) (ex 41 (op 16 30 41)) := existsAt 37 f (by decide)
    have n := Seq.deny w a.second.weak
    exact Seq.intro (Seq.pair n q).weak

private def inRange : Seq ctx (all 36 (all 37 (imp (query 40 36 37) (mem 37 3)))) := by
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.gen 37 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply branch (classify.spec.spec.weak.mp Seq.top)
  · exact back (p:=mem 37 3) (i:=37) (j:=31) Seq.top.second valIn.weak.weak (by decide)
  · exact original.second.spec.spec.weak.weak.mp Seq.top.second

private def unique (x y : Nat) := all 38 (imp (query 40 x 38) (eq y 38))
private def totalAt (x : Nat) := ex 37 (conj (query 40 x 37) (unique x 37))
private def atNew : Seq ctx (totalAt 30) := by
  have u : Seq ctx (imp (query 40 30 38) (row 30 38)) :=
    (classify.inst 30 (by decide)).inst 38 (by decide)
  have k : Seq ctx (unique 30 31) := by
    apply Seq.gen 38 _ (fresh (by decide +kernel))
    apply Seq.intro
    have h : Seq (query 40 30 38::ctx) (row 30 38) := u.weak.mp Seq.top
    have d : Seq (query 40 30 38::ctx) (changed 30 38) :=
      Seq.raa (Seq.ax (.refl 30)) (h.weak.mp Seq.top).first
    exact back (p:=eq 31 38) (i:=38) (j:=31) d.second (Seq.ax (.refl 31)) (by decide)
  exact existsAt 31 (Seq.pair atIndex k) (by decide)

private def oldValue := conj (query 10 36 37) (all 38 (imp (query 10 36 38) (eq 37 38)))
private def away : Seq (neg (eq 36 30)::mem 36 6::ctx) (totalAt 36) := by
  let Δ := neg (eq 36 30)::mem 36 6::ctx
  have h : Seq Δ (ex 37 oldValue) := original.first.second.spec.weak.weak.mp Seq.top.weak
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
  let Ξ := oldValue::Δ
  have d : Seq Ξ oldValue := Seq.top
  have n : Seq Ξ (neg (eq 36 30)) := Seq.top.weak
  have k := off.spec.spec.weak.weak.weak.mp (Seq.pair n d.first)
  have u : Seq Ξ (imp (query 40 36 38) (row 36 38)) :=
    (classify.spec.inst 38 (by decide)).weak.weak.weak
  have e : Seq Ξ (neg (changed 36 38)) := Seq.deny Seq.top.first n.weak
  have a : Seq Ξ (unique 36 37) := Seq.gen 38
    (Seq.intro (d.second.spec.weak.mp ((u.weak.mp Seq.top).mp e.weak).second))
    (fresh (by decide +kernel))
  exact Seq.witness 37 (Seq.pair k a)

private def total : Seq ctx (all 36 (imp (mem 36 6) (totalAt 36))) := by
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply branch (Seq.self (neg (eq 36 30)))
  · exact back (p:=totalAt 36) (i:=36) (j:=30) Seq.top atNew.weak.weak (by decide)
  · exact away

def derive : Tree (imp (maps 10 6 3) (imp (mem 30 6) (imp (mem 31 3)
    (ex 40 (conj (Quantified.update 10 3) (query 40 30 31)))))) := by
  let Δ := [mem 31 3,mem 30 6,maps 10 6 3]
  have h : Seq Δ (ex 40 (conj (Quantified.update 10 3) (query 40 30 31))) := by
    apply Seq.obtainEx (Seq.mp.liftTree newPair) _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree ambient) _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide +kernel)) (by decide)
    have m : Seq ctx (maps 40 6 3) := Seq.pair (Seq.pair clean total) inRange
    exact Seq.witness 40 (Seq.pair (Seq.pair m off) atIndex)
  exact h.intro.intro.intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.C2.TupleUpdate

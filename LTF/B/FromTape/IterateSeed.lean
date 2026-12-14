import LTF.B.FromTape.IterateGenerate

/-! Combine simultaneous universal hypotheses pointwise. Conversely,
pair a universal hypothesis with the existing graph entries to
reconstruct the existential step for an arbitrary recursion relation. -/
namespace LTF.B.FromTape.Iterate.Seed
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow both same under contraCov)
open Body.Witness.Index (sound)

variable {a b c : Formula}

def compose (p : Arrow a b) (q : Arrow b c) : Arrow a c := by
  have h : Seq [a] b := (Seq.mp.liftTree p).mp Seq.top
  exact ((Seq.mp.liftTree q).mp h).intro.proof

def law (p : Formula) := all 8 (imp (mem 8 0) (all 9 (imp (Formula.succAt 8 9)
  (all 10 (imp (query 8 10) (all 11 (imp (query 9 11) p)))))))

def mapLaw (u : Arrow a b) : Arrow (law a) (law b) :=
  under 8 (contraCov (same (mem 8 0)) (under 9 (contraCov (same (Formula.succAt 8 9))
    (under 10 (contraCov (same (query 8 10))
      (under 11 (contraCov (same (query 9 11)) u)))))))

private def zipImp (p : Formula) (h : Arrow (conj a b) c) :
    Arrow (conj (imp p a) (imp p b)) (imp p c) := by
  let Δ := [p,conj (imp p a) (imp p b)]
  have x : Seq Δ p := Seq.top
  have f : Seq Δ (conj (imp p a) (imp p b)) := Seq.top.weak
  exact ((Seq.mp.liftTree h).mp ((f.first.mp x).pair (f.second.mp x))).intro.intro.proof

private def zipAll (i : Nat) (h : Arrow (conj a b) c) :
    Arrow (conj (all i a) (all i b)) (all i c) := by
  let p := conj (all i a) (all i b)
  have u : Seq [p] p := Seq.top
  have t := (Seq.mp.liftTree h).mp (u.first.spec.pair u.second.spec)
  exact (Seq.gen i t (by simp [Fresh,p,conj,occurs])).intro.proof

def mergeLaw (h : Arrow (conj a b) c) : Arrow (conj (law a) (law b)) (law c) :=
  zipAll 8 (zipImp (mem 8 0) (zipAll 9 (zipImp (Formula.succAt 8 9)
    (zipAll 10 (zipImp (query 8 10) (zipAll 11 (zipImp (query 9 11) h)))))))

private def zipEx (i : Nat) (h : Arrow (conj a b) c) :
    Arrow (conj (ex i a) (all i b)) (ex i c) := by
  let p := conj (ex i a) (all i b)
  have u : Seq [p] p := Seq.top
  have v : Seq (a::[p]) a := Seq.top
  have w := (Seq.mp.liftTree h).mp (v.pair u.second.spec.weak)
  exact (Seq.obtainEx u.first (Seq.witness i w) (by simp [Fresh,p,conj,ex,occurs])
    (by simp [ex,occurs])).intro.proof

private def extract (p : Formula) (h : Arrow (conj a b) c) :
    Arrow (conj (conj p a) (imp p b)) (conj p c) := by
  let f := conj (conj p a) (imp p b)
  have q : Seq [f] f := Seq.top
  have u := (Seq.mp.liftTree h).mp (q.first.second.pair (q.second.mp q.first.first))
  exact (q.first.first.pair u).intro.proof

private def final (p q : Formula) : Arrow (conj p (imp p q)) (conj p q) := by
  have h : Seq [conj p (imp p q)] (conj p (imp p q)) := Seq.top
  exact (h.first.pair (h.second.mp h.first)).intro.proof

def seed := all 8 (imp (mem 8 0) (ex 9 (conj (Formula.succAt 8 9)
  (ex 10 (conj (query 8 10) (ex 11 (query 9 11)))))))

def filled (p : Formula) := all 8 (imp (mem 8 0) (ex 9 (conj (Formula.succAt 8 9)
  (ex 10 (conj (query 8 10) (ex 11 (conj (query 9 11) p)))))))

def fill (p : Formula) : Arrow (conj seed (law p)) (filled p) :=
  zipAll 8 (zipImp (mem 8 0) (zipEx 9 (extract (Formula.succAt 8 9)
    (zipEx 10 (extract (query 8 10) (zipEx 11 (final (query 9 11) p)))))))

private def shifted := all 8 (imp (mem 8 0) (ex 17 (conj (Formula.succAt 8 17)
  (ex 18 (conj (query 8 18) (ex 19 (query 17 19)))))))

private def generate : Arrow frame shifted := by
  let Δ := [mem 8 0,frame]
  have m : Seq Δ (mem 8 0) := Seq.top
  have h : Seq Δ frame := Seq.top.weak
  have b : Seq Δ (Induction.result (below 0)) := Seq.mp.liftTree memberBound
  have n : Seq Δ (nat 8) := ((b.spec.mp h.first).spec.mp m).first
  have j := (Seq.mp.liftTree Generate.next).mp n
  have g : Seq (Formula.succAt 8 17::Δ) (Formula.succAt 8 17) := Seq.top
  have t := (((Seq.mp.liftTree Generate.inDomain).mp h.first).mp h.second.first).mp m
  have e := t.weak.mp g
  have l := (Seq.mp.liftTree Generate.firstValue).mp
    ((h.second.second.inst 8 (by decide)).weak.mp e.first)
  have r := (Seq.mp.liftTree Generate.secondValue).mp
    ((h.second.second.inst 17 (by decide)).weak.mp e.second)
  have u : Seq (query 8 18::Formula.succAt 8 17::Δ) (query 8 18) := Seq.top
  have w := Seq.obtainEx l (Seq.witness 18 (u.pair r.weak)) (fresh (by decide)) (by decide)
  have o := Seq.obtainEx j (Seq.witness 17 (g.pair w)) (fresh (by decide)) (by decide)
  exact (Seq.gen 8 o.intro (fresh (by decide))).intro.proof

def actual : Arrow frame seed := compose generate (sound rfl)

def existsSteps (p : Formula) : Arrow (conj frame (law p)) (filled p) :=
  compose (both actual (same _)) (fill p)

def packed (p : Formula) := all 8 (imp (mem 8 0) (ex 9 (ex 10 (ex 11
  (conj (Formula.succAt 8 9) (conj (query 8 10) (conj (query 9 11) p)))))))

open Body.Witness (moveIn underEx)

def pack (p : Formula) : Arrow (filled p) (packed p) := by
  let r := conj (query 8 10) (conj (query 9 11) p)
  have h := moveIn 11 (query 8 10) (conj (query 9 11) p) (by decide)
  have a := both (same (Formula.succAt 8 9)) (underEx 10 h)
  have b := moveIn 10 (Formula.succAt 8 9) (ex 11 r) (by decide)
  have c := underEx 10 (moveIn 11 (Formula.succAt 8 9) r (by decide))
  exact under 8 (contraCov (same (mem 8 0)) (underEx 9 (compose a (compose b c))))

end LTF.B.FromTape.Iterate.Seed

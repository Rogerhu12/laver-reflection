import LTF.UG3.Arity

namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Three (tag need clause fresh)
open SyntaxTags (label)
open Ordered (op)
set_option maxRecDepth 8192

def license (k x y : Nat) := clause k x y (mem 52 7)
def built (k c a b : Nat) := conj (mem c 7) (tag k c a b)
def request (k x y a b : Nat) :=
  imp (mem a x) (imp (mem b y) (ex 52 (built k 52 a b)))

private def produce (k x y : Nat) (hx : x < 10) (hy : y < 10) :
    Rule (license k x y) (all 50 (all 51 (request k x y 50 51))) := by
  let Γ := [mem 51 y,mem 50 x,license k x y]
  have r : Seq Γ (license k x y) := Seq.top.weak.weak
  have u : Seq (tag k 52 50 51::Γ) (need k x y) :=
    Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have m := r.spec.spec.spec.weak.mp u
  have f : Fresh 52 Γ := by
    have b : Fresh 52 [license k x y] := by simp [Fresh,license,clause,occurs]
    have p : 52 ≠ x := by omega
    have q : 52 ≠ y := by omega
    exact (b.cons (by simp [occurs,p])).cons (by simp [occurs,q])
  have d : Seq Γ (ex 52 (built k 52 50 51)) :=
    Seq.obtainEx (Seq.mp.liftTree (Three.tagExists k))
      (Seq.witness 52 (Seq.pair m Seq.top)) f (by simp [ex,occurs])
  have t := Seq.gen 51 d.intro.intro (by simp [Fresh,license,clause,occurs])
  exact (Seq.gen 50 t (by simp [Fresh,license,clause,occurs])).intro.proof

private def grow {Γ : List Formula} {k x y a b : Nat} (hx : x < 10) (hy : y < 10)
    (ha : 80 ≤ a) (hb : 80 ≤ b) (d : Seq Γ (license k x y)) :
    Seq Γ (request k x y a b) := by
  have w := (Seq.mp.liftTree (produce k x y hx hy)).mp d
  have x0 : x ≠ 50 := by omega
  have y0 : y ≠ 50 := by omega
  have x1 : x ≠ 51 := by omega
  have y1 : y ≠ 51 := by omega
  have a1 : a ≠ 51 := by omega
  have l : Seq Γ (all 51 (request k x y a 51)) := by
    have ok : (all 51 (request k x y 50 51)).allowed 50 a = true := by
      have u : 51 ≠ a := by omega
      have v : 52 ≠ a := by omega
      simp [request,built,ex,conj,allowed,u,v,tagAllowed k 52 50 51 50 a (by decide) (by omega)]
    have p := w.inst a ok
    simpa [request,built,ex,conj,change,x0,y0,tagChange k 52 50 51 50 a (by decide),substAt] using p
  have ok : (request k x y a 51).allowed 51 b = true := by
    have v : 52 ≠ b := by omega
    simp [request,built,ex,conj,allowed,v,tagAllowed k 52 a 51 51 b (by decide) (by omega)]
  have p := l.inst b ok
  simpa [request,built,ex,conj,change,x1,y1,a1,tagChange k 52 a 51 51 b (by decide),substAt] using p

theorem opFree {z a b x : Nat} (f : 20 ≤ x) (e : x ≠ z) (u : x ≠ a) (v : x ≠ b) :
    (op z a b).occurs x = false := by
  have d : x ≠ 17 := by omega
  have g : x ≠ 18 := by omega
  have h : x ≠ 19 := by omega
  simp [op,Restriction.unordered,ex,iff,conj,occurs,d,g,h,e,u,v]

theorem unitFree {k z a x : Nat} (f : 20 ≤ x) (e : x ≠ z) (u : x ≠ a) :
    (unaryTag k z a).occurs x = false := by
  have d : x ≠ 15 := by omega
  have t := opFree f e d u
  simp [unaryTag,ex,conj,occurs,t,labelFree k x f]

theorem tagFree {k z a b x : Nat} (f : 20 ≤ x) (e : x ≠ z) (u : x ≠ a) (v : x ≠ b) :
    (tag k z a b).occurs x = false := by
  have d : x ≠ 14 := by omega
  have t := opFree f d u v
  have w := unitFree (k := k) f e d
  change (ex 14 (conj (op 14 a b) (unaryTag k z 14))).occurs x = false
  simp [ex,conj,occurs,t,w]

def create {Γ : List Formula} {k x y a b c : Nat}
    (hx : x < 10) (hy : y < 10) (ha : 80 ≤ a) (hb : 80 ≤ b)
    (ac : a < c) (bc : b < c)
    (d : Seq Γ (license k x y)) (l : Seq Γ (mem a x)) (r : Seq Γ (mem b y)) :
    Seq Γ (ex c (built k c a b)) := by
  have s := ((grow hx hy ha hb d).mp l).mp r
  let p := ex 52 (built k 52 a b)
  have w : Seq [p] (ex c (built k c a b)) := by
    apply moveEx (Seq.top (p := p)) (by simp [Fresh,p,ex,occurs])
    · have t := tagFree (k := k) (z := c) (a := a) (b := b) (x := 52)
        (by decide) (by omega) (by omega) (by omega)
      have u : 52 ≠ c := by omega
      simp [built,conj,occurs,t,u]
    · simp [built,conj,allowed,tagAllowed k c a b c 52 (by omega) (by decide)]
    · have x0 : 7 ≠ c := by omega
      have x1 : a ≠ c := by omega
      have x2 : b ≠ c := by omega
      simp [built,conj,change,tagChange k c a b c 52 (by omega),substAt,x0,x1,x2]
  exact (Seq.mp.liftTree w.intro.proof).mp s

def unaryLicense := Three.unary (mem 52 7)
def builtNot (c a : Nat) := conj (mem c 7) (unaryTag 2 c a)

private def produceNot : Rule unaryLicense (all 51 (imp (mem 51 7)
    (ex 52 (builtNot 52 51)))) := by
  let Γ := [mem 51 7,unaryLicense]
  have d : Seq Γ unaryLicense := Seq.top.weak
  have z : Seq [] (ex 52 (unaryTag 2 52 51)) :=
    Three.alpha ((Seq.mp.liftTree (.generalize 31 SyntaxTags.negExists)).inst 51 (by decide))
      (by decide)
  have u : Seq Γ (ex 52 (builtNot 52 51)) := by
    apply Seq.obtainEx (Seq.mp.liftTree z.proof) _ (fresh (by decide)) (by decide)
    have t : Seq (unaryTag 2 52 51::Γ) (unaryTag 2 52 51) := Seq.top
    exact Seq.witness 52 (Seq.pair (d.spec.spec.weak.mp (Seq.pair Seq.top.weak t)) t)
  exact (Seq.gen 51 u.intro (fresh (by decide))).intro.proof

def createNot {Γ : List Formula} {a c : Nat} (ha : 80 ≤ a) (ac : a < c)
    (d : Seq Γ unaryLicense) (m : Seq Γ (mem a 7)) : Seq Γ (ex c (builtNot c a)) := by
  have z := (Seq.mp.liftTree produceNot).mp d
  have u : Seq Γ (imp (mem a 7) (ex 52 (builtNot 52 a))) := by
    have n : 52 ≠ a := by omega
    have ok : (imp (mem 51 7) (ex 52 (builtNot 52 51))).allowed 51 a = true := by
      simp [builtNot,ex,conj,allowed,n,unaryAllowed 2 52 51 51 a (by decide) (by omega)]
    simpa [builtNot,ex,conj,change,unaryChange 2 52 51 51 a (by decide),substAt] using z.inst a ok
  let p := ex 52 (builtNot 52 a)
  have w : Seq [p] (ex c (builtNot c a)) := by
    apply moveEx (Seq.top (p := p)) (by simp [Fresh,p,ex,occurs])
    · have t := unitFree (k := 2) (z := c) (a := a) (x := 52) (by decide) (by omega) (by omega)
      have n : 52 ≠ c := by omega
      simp [builtNot,conj,occurs,t,n]
    · simp [builtNot,conj,allowed,unaryAllowed 2 c a c 52 (by omega) (by decide)]
    · have e : 7 ≠ c := by omega
      have f : a ≠ c := by omega
      simp [builtNot,conj,change,unaryChange 2 c a c 52 (by omega),substAt,e,f]
  exact (Seq.mp.liftTree w.intro.proof).mp (u.mp m)

end LTF.UG3.Arity

import LTF.UG3.RankInputs
import LTF.UG3.TruthBound
import LTF.UG3.ThreeTruth

/-! Relativize grouped quantifier prefixes. The range test may use
the whole antecedent, including an entry in a graph. -/
namespace LTF.UG3.TableTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same inside someIn localTest)
open Inward (sameIn twoPoints coordinateTest)
set_option maxRecDepth 8192

def atR (x : Nat) := mem x 200
def pair (i j : Nat) := twoPoints 200 i j
def three (i j k : Nat) := conj (atR i) (pair j k)
abbrev SameAt (Γ : List Formula) (p : Formula) := Same Γ 200 p

variable {i j k : Nat} {Γ : List Formula} {a b p : Formula}

private theorem tail {q : Formula} (h : Fresh j (q::Γ)) : Fresh j Γ :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

private theorem left {x z : Nat} (h : Fresh x (atR z::Γ)) (p : Formula) (f : p.occurs x = false) :
    (inside 200 z p).occurs x = false := by
  have e : (mem z 200).occurs x = false := h _ List.mem_cons_self
  change (x != z && ((mem z 200).occurs x || p.occurs x)) = false
  simp [e, f]

def readable (h : Seq Γ (coordinateTest 200 p i j)) (t : Seq Γ (pair i j)) :
    SameAt Γ p :=
  Seq.pair (Seq.intro (h.first.weak.mp Seq.top).second) (h.second.mp t)

def both (h : SameAt Γ a) (u : SameAt Γ b) : SameAt Γ (conj a b) :=
  Relativize.both h u.weak

def implies (h : SameAt Γ a) (u : SameAt Γ b) : SameAt Γ (imp a b) :=
  Relativize.implication h u.weak

def allTwo (d : SameAt (atR j::atR i::Γ) (imp a b))
    (r : Seq Γ (imp a (pair i j)))
    (fi : Fresh i Γ) (fj : Fresh j (atR i::Γ)) :
    SameAt Γ (all i (all j (imp a b))) := by
  let w := imp a b
  have test := localTest (localTest d fj) fi
  have f : Seq Γ (imp (all i (all j w)) (inside 200 i (inside 200 j w))) := by
    let q := all i (all j w)
    have u : Seq (q::Γ) q := Seq.top
    have l : Seq (atR i::q::Γ) (inside 200 j w) :=
      (Relativize.narrow w 200 (tail fj)).weak.weak.mp u.spec.weak
    exact (Seq.gen i l.intro (fi.cons (by simp [q,occurs]))).intro
  have g : Seq Γ (imp (inside 200 i (inside 200 j w)) (all i (all j w))) := by
    let q := inside 200 i (inside 200 j w)
    have h : Seq (a::q::Γ) q := Seq.top.weak
    have e : Seq (a::q::Γ) (pair i j) := r.weak.weak.mp Seq.top
    have u := ((h.spec.mp e.first).spec.mp e.second).mp (Seq.top : Seq (a::q::Γ) a)
    have k := Seq.gen j u.intro ((tail fj).cons (left fj _ (by simp [inside,occurs])))
    exact (Seq.gen i k (fi.cons (by simp [q,inside,occurs]))).intro
  exact Seq.pair (Seq.intro (test.first.weak.mp (f.weak.mp Seq.top)))
    (Seq.intro (g.weak.mp (test.second.weak.mp Seq.top)))

def allThree (d : SameAt (atR k::atR j::atR i::Γ) (imp a b))
    (r : Seq Γ (imp a (three i j k)))
    (fi : Fresh i Γ) (fj : Fresh j (atR i::Γ)) (fk : Fresh k (atR j::atR i::Γ)) :
    SameAt Γ (all i (all j (all k (imp a b)))) := by
  let w := imp a b
  have test := localTest (localTest (localTest d fk) fj) fi
  have f : Seq Γ (imp (all i (all j (all k w))) (inside 200 i (inside 200 j (inside 200 k w)))) := by
    let q := all i (all j (all k w))
    have u : Seq (q::Γ) q := Seq.top
    have l : Seq (atR j::atR i::q::Γ) (inside 200 k w) :=
      (Relativize.narrow w 200 (tail (tail fk))).weak.weak.weak.mp u.spec.spec.weak.weak
    have e := Seq.gen j l.intro (((tail fj).cons (by simp [q,occurs])).cons
      (fj _ List.mem_cons_self))
    exact (Seq.gen i e.intro (fi.cons (by simp [q,occurs]))).intro
  have g : Seq Γ (imp (inside 200 i (inside 200 j (inside 200 k w))) (all i (all j (all k w)))) := by
    let q := inside 200 i (inside 200 j (inside 200 k w))
    have h : Seq (a::q::Γ) q := Seq.top.weak
    have e : Seq (a::q::Γ) (three i j k) := r.weak.weak.mp Seq.top
    have u := (((h.spec.mp e.first).spec.mp e.second.first).spec.mp e.second.second).mp
      (Seq.top : Seq (a::q::Γ) a)
    have m := Seq.gen k u.intro ((tail (tail fk)).cons (left (tail fk) _ (left fk _ (by simp [inside,occurs]))))
    have n := Seq.gen j m ((tail fj).cons (left fj _ (by simp [inside,occurs])))
    exact (Seq.gen i n (fi.cons (by simp [q,inside,occurs]))).intro
  exact Seq.pair (Seq.intro (test.first.weak.mp (f.weak.mp Seq.top)))
    (Seq.intro (g.weak.mp (test.second.weak.mp Seq.top)))

def exTwo (d : SameAt (atR j::atR i::Γ) p)
    (r : Seq Γ (imp p (pair i j)))
    (fi : Fresh i Γ) (fj : Fresh j (atR i::Γ)) : SameAt Γ (ex i (ex j p)) := by
  have b : Seq (atR i::Γ) (imp p (atR j)) := Seq.intro (r.weak.weak.mp Seq.top).second
  have h := Relativize.existential d (Relativize.findsWhen p b fj) fj
  have q : Seq (ex j p::Γ) (atR i) := by
    have v : Seq (ex j p::Γ) (ex j p) := Seq.top
    apply Seq.obtainEx v _ ((tail fj).cons (by simp [ex,occurs])) (fj _ List.mem_cons_self)
    exact (r.weak.weak.mp Seq.top).first
  exact Relativize.existential h (Relativize.findsWhen _ q.intro fi) fi

end LTF.UG3.TableTest

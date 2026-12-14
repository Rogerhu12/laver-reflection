import LTF.UG4.Tags

/-! Three fixed internal coordinates suffice. A representation includes
formation, and a uniform evaluation rule for every assignment naming
the three values. Formula parameters below are Hilbert syntax. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def names (s x y z : Nat) := conj (query s 20 x) (conj (query s 21 y) (query s 23 z))
def atValues (s x y z : Nat) := conj (model 50 51)
  (conj (maps s 6 50) (names s x y z))
def g := atValues 10 60 61 62
def verified (c : Nat) (p : Formula) := all 50 (all 51 (all 10
  (all 60 (all 61 (all 62 (imp g (iff (query 51 c 10) p)))))))
def token (c : Nat) (p : Formula) := conj (mem c 7) (verified c p)
abbrev Rep (p : Formula) := Rule basis (ex 22 (token 22 p))
def clean (c : Nat) (Γ : List Formula) := Γ.all (fun r => !r.occurs c)
def available (Γ : List Formula) := [50,51,10,60,61,62].all (fun i => clean i Γ)

variable {Γ : List Formula} {p q r u : Formula} {c : Nat}

def sealEvaluation (f : available Γ = true) (t : Seq (g::Γ) (iff (query 51 c 10) p)) :
    Seq Γ (verified c p) := by
  simp only [available,clean,List.all_cons,Bool.and_eq_true] at f
  exact Seq.gen 50 (Seq.gen 51 (Seq.gen 10 (Seq.gen 60 (Seq.gen 61 (Seq.gen 62
    t.intro (clearSlots f.2.2.2.2.2.1)) (clearSlots f.2.2.2.2.1))
      (clearSlots f.2.2.2.1)) (clearSlots f.2.2.1)) (clearSlots f.2.1)) (clearSlots f.1)

def specialize (t : Seq Γ (token c p)) (h : Seq Γ g) : Seq Γ (iff (query 51 c 10) p) :=
  t.second.spec.spec.spec.spec.spec.spec.mp h

def link (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

def inverse (a : Seq Γ (iff p q)) : Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (a.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (a.first.weak.weak.mp Seq.top) Seq.top.weak))

def imply (a : Seq Γ (iff p q)) (b : Seq Γ (iff r u)) :
    Seq Γ (iff (imp p r) (imp q u)) := by
  apply Seq.pair
  · apply Seq.intro
    apply Seq.intro
    exact b.first.weak.weak.mp (Seq.top.weak.mp (a.second.weak.weak.mp Seq.top))
  · apply Seq.intro
    apply Seq.intro
    exact b.second.weak.weak.mp (Seq.top.weak.mp (a.first.weak.weak.mp Seq.top))

def lawsHere (h : Seq Γ g) : Seq Γ (lawsAt 10 50 51) :=
  h.first.second.spec.mp h.second.first

def fits (c : Nat) (p : Formula) :=
  (token 22 p).allowed 22 c && decide ((token 22 p).change 22 c = token c p)

def close (f : fits c p = true) (t : Seq Γ (token c p)) :
    Seq Γ (ex 22 (token 22 p)) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at f
  have n : Seq (all 22 (neg (token 22 p))::Γ) (all 22 (neg (token 22 p))) := Seq.top
  have k : Seq (all 22 (neg (token 22 p))::Γ) (neg (token c p)) := by
    rw [← f.2]
    exact n.inst c f.1
  exact Seq.deny t.weak k

def opens (c : Nat) (p : Formula) :=
  !(ex c (token c p)).occurs 22 &&
    ((token c p).allowed c 22 && decide ((token c p).change c 22 = token 22 p))

def openToken (f : opens c p = true) (a : Rep p) : Seq [basis] (ex c (token c p)) := by
  simp only [opens,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at f
  have h : Seq [token 22 p,basis] (token 22 p) := Seq.top
  have t : Seq [token 22 p,basis] (ex c (token c p)) := by
    let n := all c (neg (token c p))
    have d : Seq [n,token 22 p,basis] n := Seq.top
    have k : Seq [n,token 22 p,basis] (neg (token 22 p)) := by
      have v : Seq [n,token 22 p,basis] (neg ((token c p).change c 22)) :=
        d.inst 22 f.2.1
      rw [f.2.2] at v
      exact v
    exact Seq.deny h.weak k
  exact Seq.obtainEx ((Seq.mp.liftTree a).mp Seq.top) t (clearSlots (by decide)) f.1

def repNeg (a : Rep p)
    (u : available [SyntaxTags.negCode,token 31 p,basis] = true := by decide +kernel)
    (v : fits 32 (neg p) = true := by decide +kernel)
    (w : opens 31 p = true := by decide +kernel)
    (f : clean 32 [token 31 p,basis] = true := by decide +kernel)
    (l : (ex 22 (token 22 (neg p))).occurs 32 = false := by decide +kernel)
    (k : (ex 22 (token 22 (neg p))).occurs 31 = false := by decide +kernel) :
    Rep (neg p) := by
  let Γ := [SyntaxTags.negCode,token 31 p,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  have b : Seq Γ (token 31 p) := Seq.top.weak
  have r : Seq Γ Quantified.ng := Seq.pair b.first Seq.top
  have m := h.second.second.second.first.spec.spec.mp r
  have e : Seq (g::Γ) g := Seq.top
  have z := (lawsHere e).second.second.first.spec.spec.mp r.weak
  have t := sealEvaluation u (link z (inverse (specialize b.weak e)))
  have y := close v (Seq.pair m t)
  have x := Seq.obtainEx (Seq.mp.liftTree SyntaxTags.negExists) y (clearSlots f) l
  have d : Seq [basis] (ex 31 (token 31 p)) :=
    openToken w a
  exact (Seq.obtainEx d x (clearSlots (by decide)) k).intro.proof

def repImp (a : Rep p) (b : Rep q)
    (u : available [tag 3,token 32 q,token 30 p,basis] = true := by decide +kernel)
    (v : fits 33 (imp p q) = true := by decide +kernel)
    (w : opens 30 p = true := by decide +kernel)
    (x : opens 32 q = true := by decide +kernel)
    (f : clean 33 [token 32 q,token 30 p,basis] = true := by decide +kernel)
    (l : clean 32 [token 30 p,basis] = true := by decide +kernel)
    (k : (ex 22 (token 22 (imp p q))).occurs 33 = false := by decide +kernel)
    (j : (ex 22 (token 22 (imp p q))).occurs 32 = false := by decide +kernel)
    (i : (ex 22 (token 22 (imp p q))).occurs 30 = false := by decide +kernel) :
    Rep (imp p q) := by
  let Γ := [tag 3,token 32 q,token 30 p,basis]
  have h : Seq Γ basis := Seq.top.weak.weak.weak
  have t : Seq Γ (token 30 p) := Seq.top.weak.weak
  have s : Seq Γ (token 32 q) := Seq.top.weak
  have r : Seq Γ input := Seq.pair t.first (Seq.pair s.first Seq.top)
  have m := h.second.second.first.spec.spec.spec.mp r
  have e : Seq (g::Γ) g := Seq.top
  have z := (lawsHere e).second.second.second.first.spec.spec.spec.mp r.weak
  have y := sealEvaluation u (link z (imply (specialize t.weak e) (specialize s.weak e)))
  have d := close v (Seq.pair m y)
  have o := Seq.obtainEx (Seq.mp.liftTree (code 3)) d (clearSlots f) k
  have a₀ : Seq [basis] (ex 30 (token 30 p)) :=
    openToken w a
  have b₀ : Seq [basis] (ex 32 (token 32 q)) :=
    openToken x b
  have m₀ := Seq.obtainEx b₀.weak o (clearSlots l) j
  exact (Seq.obtainEx a₀ m₀ (clearSlots (by decide)) i).intro.proof

end LTF.UG4.Transfer.Syntax

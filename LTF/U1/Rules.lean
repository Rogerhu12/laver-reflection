import LTF.Integration.FixedTape

/-! Structural rules for composing the two open ZF deductions.
All arguments are syntax or derivations in the original five-constructor calculus. -/
namespace LTF.U1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula

abbrev Rule (p q : Formula) := Tree (imp p q)

variable {p q r : Formula}

def cut (a : Rule p q) (b : Rule q r) : Rule p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

def both (a : Rule p q) (b : Rule p r) : Rule p (conj q r) := by
  have h : Seq [p] p := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree a).mp h) ((Seq.mp.liftTree b).mp h)).intro.proof

def keep (a : Rule p q) : Rule p (conj p q) :=
  both (Seq.self (Γ := []) p).proof a

def project : Rule (conj p q) p :=
  (Seq.top (Γ := []) (p := conj p q)).first.intro.proof

def forgetOne (v : Nat) (g : q.occurs v = false) (d : Rule p q) :
    Rule (ex v p) q :=
  (OpenB.hide (Γ := []) (p := p) (q := q) v ⟨d⟩ (by simp [Fresh]) g).intro.proof

/-- Close the continuation first. Only the *result* must be free of
the local names. In particular the premises may still use every graph. -/
def forgetBlock (g : OpenB.UnaryGoal q) (d : Rule p q) :
    (vs : List Nat) → 0 ∉ vs → Rule (Height.block vs p) q
  | [], _ => d
  | v :: rest, h =>
    forgetOne v (g v (fun e => h (List.mem_cons.mpr (.inl e.symm))))
      (forgetBlock g d rest (fun m => h (List.mem_cons_of_mem _ m)))

/-- The input is existentially bound at 58 or 76, in descending order. -/
def forgetBind (g : OpenB.UnaryGoal q) (d : Rule p q) : (n : Nat) → Rule (Stage.bind p n) q
  | 0 => d
  | n+1 => forgetOne (n+1) (g _ (Nat.succ_ne_zero n)) (forgetBind g d n)

def introduceBind (p : Formula) : (n : Nat) → Rule p (Stage.bind p n)
  | 0 => (Seq.self (Γ := []) p).proof
  | n+1 => by
    have h : Seq [p] (Stage.bind p n) := ⟨introduceBind p n⟩
    exact (Seq.witness (n+1) h).intro.proof

def underImp (a : Formula) (d : Rule p q) : Rule (imp a p) (imp a q) := by
  have h : Seq [a,imp a p] (imp a p) := Seq.top.weak
  exact ((Seq.mp.liftTree d).mp (h.mp Seq.top)).intro.intro.proof

def underAll (v : Nat) (d : Rule p q) : Rule (all v p) (all v q) := by
  have h : Seq [all v p] (all v p) := Seq.top
  exact (Seq.gen v ((Seq.mp.liftTree d).mp h.spec) (by simp [Fresh,occurs])).intro.proof

/-- Work under the two shadowing binders without generalizing a name
free in the original embedding context. -/
def underBackwards (d : Rule p q) : Rule (Statement.backwards p) (Statement.backwards q) :=
  underAll 1 (underImp (Statement.successor 1 0) (underAll 0
    (underImp Statement.inductiveAtZero (underImp (Statement.successor 0 1) d))))

end LTF.U1

import LTF.Integration.FixedTape

/-! Pure object-language cut rules for a sequent under the outer
universal closure of the concrete embedding. -/
namespace LTF.C.Hilbert.DirectRules
open Formula OpenB

variable {p q r : Formula}

def underContext {p q : Formula} (Γ : List Formula) (d : Seq Γ (imp p q)) :
    Tree (imp (wrap Γ p) (wrap Γ q)) := by
  match Γ with
  | [] => exact d.proof
  | a::Γ =>
    have k : Seq Γ (imp (imp a p) (imp a q)) := (Seq.ax (.apply a p q)).mp d.intro
    exact underContext Γ k

def underAll (i : Nat) (d : Tree (imp p q)) : Tree (imp (all i p) (all i q)) := by
  have a : Seq [all i p] p := Seq.top.spec
  exact (Seq.gen i ((Seq.mp.liftTree d).mp a) (by simp [Fresh,occurs])).intro.proof

def underBlock (n : Nat) (d : Tree (imp p q)) :
    Tree (imp (block p n) (block q n)) := by
  induction n with
  | zero => exact d
  | succ i ih => exact underAll i ih

def cut (Γ : List Formula) (n : Nat) (d : Seq Γ (imp p q)) :
    Tree (imp (block (wrap Γ p) n) (block (wrap Γ q) n)) :=
  underBlock n (underContext Γ d)

def quantify (vs : List Nat) (p : Formula) := vs.foldr all p

def openWitnesses {p q : Formula} (vs : List Nat) (h : ∀ i ∈ vs, q.occurs i = false) :
    Tree (imp (quantify vs (imp p q)) (imp (Height.block vs p) q)) := by
  match vs with
  | [] => exact (Seq.self (Γ:=[]) (imp p q)).proof
  | i::vs =>
    have u := underAll i (openWitnesses (p:=p) (q:=q) vs fun j m => h j (List.mem_cons_of_mem _ m))
    let a := all i (quantify vs (imp p q))
    let b := Height.block vs p
    have t : Seq [ex i b, a] (all i (imp b q)) := (Seq.mp.liftTree u).mp Seq.top.weak
    have d : Seq [ex i b, a] q := by
      apply Seq.obtainEx Seq.top _ (by simp [Fresh,ex,a,occurs]) (h i List.mem_cons_self)
      exact t.spec.weak.mp Seq.top
    exact d.intro.intro.proof

def guards (p : Formula) := all 80 (all 81
  (imp (Statement.inductiveAtZero.change 0 80)
    (imp (succAt 80 81) (imp (succAt 81 0) p))))

private def n := Statement.inductiveAtZero.change 0 80
private def g := succAt 80 81
private def t := succAt 81 0

def applyUnderGuards (d : Tree (imp r (imp p q))) :
    Tree (imp (guards r) (imp (guards p) (guards q))) := by
  let Γ := [t,g,n,guards p,guards r]
  have a : Seq Γ (guards r) := Seq.top.weak.weak.weak.weak
  have b : Seq Γ (guards p) := Seq.top.weak.weak.weak
  have c := ((a.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have e := ((b.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have f := ((Seq.mp.liftTree d).mp c).mp e
  have z := Seq.gen 81 f.intro.intro.intro (by simp [Fresh,guards,occurs])
  exact (Seq.gen 80 z (by simp [Fresh,guards,occurs])).intro.intro.proof

end LTF.C.Hilbert.DirectRules

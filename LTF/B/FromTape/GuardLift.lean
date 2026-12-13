import LTF.B.FromTape.NaturalCode
import LTF.B.FromTape.OpenWitness

/-! Transport a fixed guard proof to the temporary used by a
prefix comparison. The two required checks are substitution graphs
of the actual raw checker. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (impS negS equal andS exS)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {a b t i k : M}

namespace Local
variable [IsPA M] {Γ : List M}

theorem indirect (wa : Formed a)
    (p : Local (negS a :: Γ) b) (q : Local (negS a :: Γ) (negS b)) :
    Local Γ a := by
  have u := Syntax.imp wa wa
  have h := discharge (Syntax.neg wa) (explode p.form (Syntax.neg u) q p)
  exact .mp (.mp (contra u wa) h) (ident wa)

theorem deny (wa : Formed a) (p : Local (a :: Γ) b) (q : Local (a :: Γ) (negS b)) :
    Local Γ (negS a) := by
  have z : Local (negS (negS a) :: Γ) a :=
    .mp (dne wa) (.hyp (Syntax.neg (Syntax.neg wa)))
  exact indirect (Syntax.neg wa) (.mp (.weak _ (discharge wa p)) z)
    (.mp (.weak _ (discharge wa q)) z)

theorem combine (p : Local Γ a) (q : Local Γ b) : Local Γ (andS a b) := by
  have w := Syntax.imp p.form (Syntax.neg q.form)
  exact deny w (.weak _ q) (.mp (.hyp w) (.weak _ p))

end Local

namespace Natural

def core : M := num (B.ArithGraph.natural (m := 1) 0).body.code
def localized (t : M) := exS (num 0) (andS (equal (num 0) t) core)

def Names (t i k : M) :=
  Formed i ∧ Formed k ∧
  Rename (num 0) t (impS guard core) (impS i k) ∧
  Rename (num 0) t (negS (andS (equal (num 0) t) core)) (negS (andS (equal t t) k))

variable [IsPA M]

theorem atTemporary (h : Names t i k) : Implies i (localized t) := by
  obtain ⟨wi,wk,r,g⟩ := h
  have orig : Implies (guard : M) core := equivalent.1
  have wo := Syntax.imp orig.1 orig.2.1
  have use := r.specialize wo (Syntax.imp wi wk)
  have p : Link i k := Prov.mp use.2.2 (Prov.gen (num 0) orig.2.2 wo) (Syntax.imp wi wk)
  have e := Syntax.eqF t t
  have m : Local [i] k := .mp (.leaf (Syntax.imp wi wk) p) (.hyp wi)
  have q : Local [i] (equal t t) := .leaf e (Prov.ax (Logical.reflRule t) e)
  have w := Syntax.conj e wk
  have first : Implies i (andS (equal t t) k) :=
    ⟨wi,w,(Local.discharge wi (q.combine m)).closed⟩
  have old := Syntax.conj (Syntax.eqF (num 0) t) orig.2.1
  have second := (g.specialize (Syntax.neg old) (Syntax.neg w)).neg
  have d : Implies (andS (equal t t) k) (negS (negS (andS (equal t t) k))) :=
    ⟨w,Syntax.neg (Syntax.neg w),(Local.dni w).closed⟩
  exact (first.trans d).trans second

/-- Once the binder graphs have been supplied there is just one
open implication left. It compares the two strictly shorter blocks
under the natural-number assumption on their common witness. -/
def Move (z f v : M) :=
  let x : M := num 0
  let y := add x (num 3)
  let target := andS (Translate.guardAt x) v
  ∃ t i k j w,
    Names t i k ∧
    Rename y t (negS target) (negS (andS (localized t) w)) ∧
    FreshFor t (Source.allS y (negS target)) ∧
    Rename t x (negS (andS i j)) (negS (andS z f)) ∧
    FreshFor x (Source.allS t (negS (andS i j))) ∧
    Implies i (impS j w)

theorem Move.opened {z f v : M} (h : Move z f v) :
    Opened (num 0) (add (num 0) (num 3)) z f (Translate.guardAt (num 0)) v := by
  obtain ⟨t,i,k,j,w,names,r₁,h₁,r₂,h₂,body⟩ := h
  exact ⟨t,i,j,localized t,w,r₁,h₁,r₂,h₂,atTemporary names,body⟩

end Natural
end LTF.B.FromTape

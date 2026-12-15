import LTF.B.FromTape.Quantified

/-! Align the scheme's computed name bound by prefixing its argument
with a provable equality. The Hilbert derivations are transported
through the whole schema, including the negative premise of Replacement. -/
namespace LTF.B.FromTape.Pad
open LTF.A.Model
open Source (equal member impS allS exS andS iffS separation replacement)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {a b c d : M}

def matrix (x a : M) := impS (equal x x) a

def Both (a b : M) := Implies a b ∧ Implies b a

variable [IsPA M]

theorem same (h : Formed a) : Both a a := ⟨Implies.refl h,Implies.refl h⟩

theorem pad (x : M) (h : Formed a) : Both (matrix x a) a := by
  have e := Syntax.eqF x x
  have d := Prov.ax (Logical.reflRule x) e
  have q := Syntax.imp e h
  exact ⟨⟨q,h,(Local.discharge q (.mp (.hyp q) (.leaf e d))).closed⟩,
    ⟨h,q,(Local.k h e).closed⟩⟩

theorem Both.neg (p : Both a b) : Both (Source.negS a) (Source.negS b) :=
  ⟨p.2.neg,p.1.neg⟩

theorem Both.imp (p : Both a b) (q : Both c d) : Both (impS a c) (impS b d) :=
  ⟨Implies.imp p.2 q.1,Implies.imp p.1 q.2⟩

theorem Both.conj (p : Both a b) (q : Both c d) : Both (andS a c) (andS b d) :=
  (p.imp q.neg).neg

theorem Both.equiv (p : Both a b) (q : Both c d) : Both (iffS a c) (iffS b d) :=
  (p.imp q).conj (q.imp p)

theorem Both.all (x : M) (p : Both a b) : Both (allS x a) (allS x b) :=
  ⟨Implies.all x p.1,Implies.all x p.2⟩

theorem Both.ex (x : M) (p : Both a b) : Both (exS x a) (exS x b) :=
  (Both.all x p.neg).neg

theorem Both.sep (h : M) (p : Both a b) :
    Both (separation h a) (separation h b) :=
  Both.all _ (Both.ex _ (Both.all _
    ((same (Syntax.memF _ _)).equiv ((same (Syntax.memF _ _)).conj p))))

theorem Both.repl (h : M) (p : Both a b) :
    Both (replacement h a) (replacement h b) :=
  Both.all _ (Both.imp
    (Both.all _ ((same (Syntax.memF _ _)).imp
      (Both.ex _ (p.conj (Both.ex _ ((same (Syntax.eqF _ _)).conj
        (Both.all _ (p.imp (same (Syntax.eqF _ _))))))))))
    (Both.ex _ (Both.all _ ((same (Syntax.memF _ _)).equiv
      (Both.ex _ ((same (Syntax.memF _ _)).conj p))))))

end LTF.B.FromTape.Pad

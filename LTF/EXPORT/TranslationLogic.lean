import LTF.EXPORT.LogicalConnectives

/-! Local deductions for the independent proof writer, with arbitrary
internal formula and variable codes. -/
namespace LTF.EXPORT.SchemeLogic
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M] {a b c d : M}

namespace Local
variable {Γ : List M}

theorem indirect (wa : Formed a)
    (p : Local (notCode a :: Γ) b) (q : Local (notCode a :: Γ) (notCode b)) :
    Local Γ a := by
  have u : Formed (arrow a a) := wa.arrow wa
  have absurd : Local (notCode a :: Γ) (notCode (arrow a a)) :=
    explode p.form u.not q p
  have h : Local Γ (arrow (notCode a) (notCode (arrow a a))) :=
    discharge wa.not absurd
  have out : Local Γ (arrow (arrow a a) a) :=
    (contra (Γ := Γ) u wa).app h (u.arrow wa)
  exact out.app (ident (Γ := Γ) wa) wa

theorem deny (wa : Formed a) (p : Local (a :: Γ) b)
    (q : Local (a :: Γ) (notCode b)) : Local Γ (notCode a) := by
  have z : Local (notCode (notCode a) :: Γ) a :=
    (dne (Γ := notCode (notCode a) :: Γ) wa).app (.hyp wa.not.not) wa
  have left : Local Γ (arrow a b) := discharge wa p
  have right : Local Γ (arrow a (notCode b)) := discharge wa q
  have yes : Local (notCode (notCode a) :: Γ) b :=
    (Local.weak (notCode (notCode a)) left).app z p.form
  have no : Local (notCode (notCode a) :: Γ) (notCode b) :=
    (Local.weak (notCode (notCode a)) right).app z q.form
  exact indirect wa.not yes no

theorem combine (p : Local Γ a) (q : Local Γ b) :
    Local Γ (andCode a b) := by
  have w : Formed (arrow a (notCode b)) := p.form.arrow q.form.not
  have yes : Local (arrow a (notCode b) :: Γ) b :=
    .weak (arrow a (notCode b)) q
  have left : Local (arrow a (notCode b) :: Γ) a :=
    .weak (arrow a (notCode b)) p
  have arrowProof : Local (arrow a (notCode b) :: Γ) (arrow a (notCode b)) := .hyp w
  have no : Local (arrow a (notCode b) :: Γ) (notCode b) :=
    arrowProof.app left q.form.not
  exact deny w yes no

theorem first (wa : Formed a) (wb : Formed b) (p : Local Γ (andCode a b)) :
    Local Γ a := by
  have na : Local (a :: notCode a :: Γ) (notCode a) := .weak a (.hyp wa.not)
  have aa : Local (a :: notCode a :: Γ) a := .hyp wa
  have nb : Local (a :: notCode a :: Γ) (notCode b) := explode wa wb.not na aa
  have z : Local (notCode a :: Γ) (arrow a (notCode b)) := discharge wa nb
  have opposite : Local (notCode a :: Γ) (notCode (arrow a (notCode b))) :=
    .weak (notCode a) p
  exact indirect wa z opposite

theorem second (wa : Formed a) (wb : Formed b) (p : Local Γ (andCode a b)) :
    Local Γ b := by
  have nb : Local (a :: notCode b :: Γ) (notCode b) := .weak a (.hyp wb.not)
  have z : Local (notCode b :: Γ) (arrow a (notCode b)) := discharge wa nb
  have opposite : Local (notCode b :: Γ) (notCode (arrow a (notCode b))) :=
    .weak (notCode b) p
  exact indirect wb z opposite

end Local

namespace Implies

theorem left (wa : Formed a) (wb : Formed b) : Implies (andCode a b) a := by
  have h : Local [andCode a b] (andCode a b) := .hyp (wa.conj wb)
  have out : Local [andCode a b] a := Local.first wa wb h
  have proof : Local [] (arrow (andCode a b) a) := Local.discharge (wa.conj wb) out
  exact ⟨wa.conj wb,wa,proof.closed⟩

theorem right (wa : Formed a) (wb : Formed b) : Implies (andCode a b) b := by
  have h : Local [andCode a b] (andCode a b) := .hyp (wa.conj wb)
  have out : Local [andCode a b] b := Local.second wa wb h
  have proof : Local [] (arrow (andCode a b) b) := Local.discharge (wa.conj wb) out
  exact ⟨wa.conj wb,wb,proof.closed⟩

theorem pair (ab : Implies a b) (ac : Implies a c) :
    Implies a (andCode b c) := by
  have leftArrow : Local [a] (arrow a b) := .leaf (ab.1.arrow ab.2.1) ab.2.2
  have rightArrow : Local [a] (arrow a c) := .leaf (ac.1.arrow ac.2.1) ac.2.2
  have leftProof : Local [a] b := leftArrow.app (.hyp ab.1) ab.2.1
  have rightProof : Local [a] c := rightArrow.app (.hyp ac.1) ac.2.1
  have joined : Local [a] (andCode b c) := leftProof.combine rightProof
  have proof : Local [] (arrow a (andCode b c)) := Local.discharge ab.1 joined
  exact ⟨ab.1,ab.2.1.conj ac.2.1,proof.closed⟩

theorem instantiate {x y : M} (wa : Formed a) (wb : Formed b)
    (r : Replaced a x y b) : Implies (universal x a) b :=
  ⟨Formed.all x wa,wb,builtInst wa wb r⟩

theorem alphaAll {x y : M} (wa : Formed a) (wb : Formed b)
    (r : Replaced a x y b) (fresh : Absent (universal x a) y) :
    Implies (universal x a) (universal y b) :=
  generalizeRight y (instantiate wa wb r) fresh

/-- Introduction uses the actual replacement certificate for the body. -/
theorem exIntro {x y : M} (wa : Formed a) (wb : Formed b)
    (r : Replaced a x y b) :
    Implies b (notCode (universal x (notCode a))) :=
  (dni wb).trans (instantiate wa.not wb.not r.not).neg

/-- Eliminate an existential when its name is absent from the result. -/
theorem exElim (x : M) (ab : Implies a b) (fresh : Absent b x) :
    Implies (notCode (universal x (notCode a))) b :=
  (generalizeRight x ab.neg fresh.not).neg.trans (dne ab.2.1)

/-- Existential congruence keeps the target body's actual self-substitution. -/
theorem move (x : M) (ab : Implies a b) (self : Self b) :
    Implies (notCode (universal x (notCode a))) (notCode (universal x (notCode b))) :=
  Implies.«exists» x ab self

theorem exAndElim (x : M) (ab : Implies (andCode a b) c) (fresh : Absent c x) :
    Implies (LTF.B.Recode.exAnd x a b) c :=
  exElim x ab fresh

/-- Equality substitution, including the equality premise in the same
object-language proof. No semantic equality is used to change a code. -/
theorem replace {x y : M} (wa : Formed a) (wb : Formed b)
    (r : Replaced a x y b) : Implies (andCode (eqCode x y) a) b := by
  have we : Formed (eqCode x y) := Formed.equal x y
  have w : Formed (andCode (eqCode x y) a) := we.conj wa
  have p : Local [andCode (eqCode x y) a] (andCode (eqCode x y) a) := .hyp w
  have eq : Local [andCode (eqCode x y) a] (eqCode x y) := Local.first we wa p
  have old : Local [andCode (eqCode x y) a] a := Local.second we wa p
  have ax : Local [andCode (eqCode x y) a] (arrow (eqCode x y) (arrow a b)) :=
    .leaf (we.arrow (wa.arrow wb)) (builtSubst wa wb r)
  have step : Local [andCode (eqCode x y) a] (arrow a b) := ax.app eq (wa.arrow wb)
  have out : Local [andCode (eqCode x y) a] b := step.app old wb
  have proof : Local [] (arrow (andCode (eqCode x y) a) b) := Local.discharge w out
  exact ⟨w,wb,proof.closed⟩

end Implies
#print axioms Implies.alphaAll
#print axioms Implies.exIntro
#print axioms Implies.exElim
#print axioms Implies.move
#print axioms Implies.exAndElim
#print axioms Implies.replace
end LTF.EXPORT.SchemeLogic

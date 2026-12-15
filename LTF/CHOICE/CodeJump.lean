import LTF.CHOICE.CodeCondition

/-! The two forcing translations are literal first-order formulas. The
inner one quantifies over all presentations of the partial-function
collapse with the specified columns. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {i j k l : Nat} {R T : Predicate}

def two (x y : X) := push (fun _ => y) x
def three (x y z : X) := push (two y z) x
def four (x y z t : X) := push (three y z t) x

theorem Coded.three (h : Coded R) :
    Coded (fun r a => R r (Syntax.three (a i) (a j) (a k))) := by
  apply (h.subst (Syntax.three i j k)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (R r)
  funext n
  match n with
  | 0 | 1 | _+2 => rfl

theorem Coded.four (h : Coded T) :
    Coded (fun r a => T r (Syntax.four (a i) (a j) (a k) (a l))) := by
  apply (h.subst (Syntax.four i j k l)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (T r)
  funext n
  match n with
  | 0 | 1 | 2 | _+3 => rfl

def Jump (R : Predicate) (r : X → X → Prop) (d δ : X) :=
  Ready r d ∧ r d δ ∧
    ∀ K L b g n, Collapse.Product r d δ K → Columns r d δ L →
      Presentation r d K L b g → Check r b δ n → R r (three b g n)

def jumpCode (R : Predicate) : Predicate := fun r a => Jump R r (a 0) (a 1)

theorem Coded.jump (h : Coded R) : Coded (fun r a => Jump R r (a i) (a j)) := by
  unfold Jump
  apply Coded.both Coded.ready
  apply Coded.both Coded.mem
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.product
  apply Coded.imp Coded.columns
  apply Coded.imp Coded.presentation
  exact Coded.imp Coded.check h.three

theorem jumpUniversal : ∃ R T : Predicate, Universal regularCode R ∧ Universal (jumpCode R) T := by
  obtain ⟨R,h⟩ := regularUniversal
  obtain ⟨T,t⟩ := Coded.universal (F := jumpCode R) h.code.jump
  exact ⟨R,T,h,t⟩

variable {d δ K L : X} {P : Poset r}

theorem Jump.apply (B : Base r) (h : Jump R r d δ) (u : Universal regularCode R)
    (m : Collapse.Product r d δ K) (v : Columns r d δ L)
    (p : Collapse.Presents r d K L P) {H : P.Cond → Prop} (C : P.Context H) :
    Ready C.mem (C.check B δ) := by
  have z := h.2.2 K L _ _ _ m v (presentsIff.mpr p) ((checkIff P B δ _).mpr rfl)
  exact u.sound (P := P) (a := fun _ => P.checkName B δ) z C

theorem jumpOfDense (B : Base r) (h : Ready r d) (m : r d δ) (u : Universal regularCode R)
    (dense : ∀ {K L : X} {P : Poset r}, Collapse.Product r d δ K → Columns r d δ L →
      Collapse.Presents r d K L P → ∀ p : P.Cond,
      ∃ (H : P.Cond → Prop) (C : P.Context H), H p ∧ Ready C.mem (C.check B δ)) :
    Jump R r d δ := by
  refine ⟨h,m,?_⟩
  intro K L b g n prod col pres t
  let Q := pres.ordered.poset
  have e : Q.checkName B δ = n := (checkIff Q B δ n).mp t
  subst n
  apply u.dense (P := Q) (a := fun _ => Q.checkName B δ)
  exact dense (P := Q) prod col (presentsIff.mp pres)

#print axioms jumpOfDense
end LTF.CHOICE.Syntax

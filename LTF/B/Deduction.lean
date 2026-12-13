import LTF.B.Program

namespace LTF.B
open X

/-- A finite program together with a static typing derivation. -/
structure Block (u : Bool) (a : X) where
  plan : Plan
  typed : Typed u plan a

/-- Temporary open derivations. The "weak" constructor matters computationally:
a theorem moved into a local context remains a single proof block on discharge. -/
inductive D (u : Bool) : List X → X → Type where
  | done {a} (p : Block u a) : D u [] a
  | hyp {g a} : D u (a :: g) a
  | weak {g a} (b : X) : D u g a → D u (b :: g) a
  | mp {g a b} : D u g (imp a b) → D u g a → D u g b
  | gen {g a} (x : Nat) (h : ∀ b ∈ g, occurs x b = false) :
      D u g a → D u g (all x a)

namespace D

variable {u : Bool} {g : List X} {a b c : X}

def block : {f : X} → D u [] f → Block u f
  | _, .done p => p
  | _, .mp p q =>
    let f := block p
    let d := block q
    ⟨_, .mp f.typed d.typed⟩
  | _, .gen x _ p => ⟨_, .gen x (block p).typed⟩

def lift (p : D u [] a) : (ctx : List X) → D u ctx a
  | [] => p
  | b :: l => .weak b (lift p l)

def axK (a b : X) : D u g (imp a (imp b a)) :=
  lift (.done ⟨_, .k a b⟩) _

def axS (a b c : X) : D u g (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) :=
  lift (.done ⟨_, .s a b c⟩) _

def axC (a b : X) : D u g (imp (imp (neg b) (neg a)) (imp a b)) :=
  lift (.done ⟨_, .c a b⟩) _

def axQ (v : Nat) (a b : X) (h : a.occurs v = false) :
    D u g (imp (all v (imp a b)) (imp a (all v b))) :=
  lift (.done ⟨_, .dist v a b h⟩) _

def ident (a : X) : D u g (imp a a) :=
  mp (mp (axS a (imp a a) a) (axK a (imp a a))) (axK a a)

/-- The deduction theorem is a compiler, including the generalisation case. -/
def ded : {f : X} → D u (a :: g) f → D u g (imp a f)
  | _, .hyp => ident _
  | f, .weak _ p => mp (axK f _) p
  | _, .mp p q => mp (mp (axS _ _ _) (ded p)) (ded q)
  | _, .gen v h p =>
      mp (axQ v _ _ (h _ (.head _)))
        (.gen v (fun d hd => h d (.tail _ hd)) (ded p))

def fixed (p : Tape) (a : X) (hc : check .zf p (a.eval 0) = true)
    (ha : a.rigid = true) : D u g a :=
  lift (.done ⟨_, .const hc ha⟩) _

def inst (x y : Nat) (a b : X)
    (h : (Origin.inst x y (a.eval 0)).read .zf = some ((imp (all x a) b).eval 0))
    (hfix : (imp (all x a) b).rigid = true) :
    D u g (imp (all x a) b) :=
  fixed _ _ (single_correct h) hfix

/-- The quantifier is eliminated at its own variable. -/
def selfInst (x : Nat) (a : X) : D u g (imp (all x a) a) :=
  lift (.done ⟨_, .selfInst x a⟩) _

def ui (x : Nat) (a : X) (ha : a.rigid = true) :
    D u g (imp (all x a) a) :=
  inst x x a a (by simp [Origin.read,eval]) (by simp [rigid, ha])

def explode (na : D u g (neg a)) (pa : D u g a) (b : X) : D u g b :=
  mp (mp (axC a b) (mp (axK (neg a) (neg b)) na)) pa

def dne (a : X) : D u [] (imp (neg (neg a)) a) :=
  ded (mp (mp (axC (neg (neg a)) a)
    (ded (explode (.weak _ .hyp) .hyp _))) .hyp)

def dni (a : X) : D u [] (imp a (neg (neg a))) :=
  mp (axC _ _) (dne (neg a))

def mt (p : D u g (imp a b)) (q : D u g (neg b)) : D u g (neg a) :=
  mp (mp (axC (neg b) (neg a))
    (ded (mp (lift (dni b) _) (mp (.weak _ p) (mp (lift (dne a) _) .hyp))))) q

/-- ∃x (A ∧ B) → C from A → B → C. Side conditions are checked
before using generalisation, with no extra quantifier rules in the verifier. -/
def unpack (x : Nat) (h : ∀ f ∈ g, occurs x f = false)
    (hc : occurs x c = false) (p : D u g (imp a (imp b c))) :
    D u g (imp (ex x a b) c) := by
  let z := all x (imp a (neg b))
  have hn : ∀ f ∈ neg c :: g, occurs x f = false := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hc
    exact h _ hf
  let q : D u (neg c :: g) z :=
    gen x hn (ded (mt (mp (.weak _ (.weak _ p)) .hyp) (.weak _ .hyp)))
  exact mp (axC (neg z) c) (ded (mp (lift (dni z) _) q))

end D
end LTF.B

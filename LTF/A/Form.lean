import LTF.A.Quote
import LTF.A.Basic

/-!
# A bounded arithmetical recognizer for the existential block and bounded matrix

Two finite sets contain the judgments "term" and "bounded formula" at a given
scope. Membership in every set pair closed under all formation rules expresses
the least such pair. Only judgments with code + scope below a common bound
are needed. The body of a bounded quantifier costs one extra slot, paid by
the strictly smaller child code. No syntactic validity test is a new symbol
in the object language.
-/
namespace LTF.A

namespace Formation
variable {n : Nat}

def node (k x y : Nat) := Code.cons k (Code.cons x y)
def mark (s c a : Nat) := HasBit s (Code.cons c a)

def termStep (s c a x y : Nat) : Prop :=
  c = node 1 0 0 ∨ (x < a ∧ c = node 0 x 0) ∨
  (mark s x a ∧ (c = node 2 x 0 ∨
    (mark s y a ∧ (c = node 3 x y ∨ c = node 4 x y ∨ c = node 5 x y))))

def bdStep (s u c a x y : Nat) : Prop :=
  c = node 10 0 0 ∨
  ((mark s x a ∧ mark s y a) ∧ (c = node 6 x y ∨ c = node 7 x y)) ∨
  ((mark u x a ∧ mark u y a) ∧ (c = node 8 x y ∨ c = node 9 x y)) ∨
  ((mark s x a ∧ mark u y (a+1)) ∧ (c = node 11 x y ∨ c = node 12 x y))

def Closed (B s u : Nat) : Prop :=
  ∀ c, c < B → ∀ a, a < B → c + a < B → ∀ x, x < c → ∀ y, y < c →
    (termStep s c a x y → mark s c a) ∧ (bdStep s u c a x y → mark u c a)

def Recognized (B p a : Nat) : Prop :=
  ∀ s, s < 2 ^ Code.cons B B → ∀ u, u < 2 ^ Code.cons B B →
    Closed B s u → mark u p a

private theorem childL (k x y : Nat) : x < node k x y :=
  Nat.lt_trans (Code.fst_lt_cons _ _) (Code.snd_lt_cons _ _)

private theorem childR (k x y : Nat) : y < node k x y :=
  Nat.lt_trans (Code.snd_lt_cons _ _) (Code.snd_lt_cons _ _)

variable {B s u : Nat}

private theorem Closed.step (cl : Closed B s u) {a k x y : Nat}
    (h : node k x y + a < B) :
    (termStep s (node k x y) a x y → mark s (node k x y) a) ∧
    (bdStep s u (node k x y) a x y → mark u (node k x y) a) :=
  cl _ (by omega) _ (by omega) h _ (childL ..) _ (childR ..)

private theorem smallL {k x y a : Nat} (h : node k x y + a < B) : x+a < B := by
  have := childL k x y
  omega

private theorem smallR {k x y a : Nat} (h : node k x y + a < B) : y+a < B := by
  have := childR k x y
  omega

private theorem smallR' {k x y a : Nat} (h : node k x y + a < B) : y+(a+1) < B := by
  have := childR k x y
  omega

theorem Closed.term (cl : Closed B s u) (t : Tm n) (h : t.code + n < B) :
    mark s t.code n := by
  induction t with
  | var i => exact (cl.step h).1 (.inr (.inl ⟨i.isLt, rfl⟩))
  | zero => exact (cl.step h).1 (.inl rfl)
  | succ _ ih => exact (cl.step h).1 (.inr (.inr ⟨ih (smallL h), .inl rfl⟩))
  | add _ _ ih jh =>
    exact (cl.step h).1 (.inr (.inr ⟨ih (smallL h), .inr ⟨jh (smallR h), .inl rfl⟩⟩))
  | mul _ _ ih jh =>
    exact (cl.step h).1 (.inr (.inr ⟨ih (smallL h), .inr ⟨jh (smallR h), .inr (.inl rfl)⟩⟩))
  | pow _ _ ih jh =>
    exact (cl.step h).1 (.inr (.inr ⟨ih (smallL h), .inr ⟨jh (smallR h), .inr (.inr rfl)⟩⟩))

theorem Closed.matrix (cl : Closed B s u) (p : Bd n) (h : p.code + n < B) :
    mark u p.code n := by
  induction p with
  | bot => exact (cl.step h).2 (.inl rfl)
  | eq x y =>
    exact (cl.step h).2 (.inr (.inl ⟨⟨cl.term x (smallL h), cl.term y (smallR h)⟩, .inl rfl⟩))
  | lt x y =>
    exact (cl.step h).2 (.inr (.inl ⟨⟨cl.term x (smallL h), cl.term y (smallR h)⟩, .inr rfl⟩))
  | imp _ _ ih jh =>
    exact (cl.step h).2 (.inr (.inr (.inl ⟨⟨ih (smallL h), jh (smallR h)⟩, .inl rfl⟩)))
  | conj _ _ ih jh =>
    exact (cl.step h).2 (.inr (.inr (.inl ⟨⟨ih (smallL h), jh (smallR h)⟩, .inr rfl⟩)))
  | all x _ ih =>
    exact (cl.step h).2 (.inr (.inr (.inr ⟨⟨cl.term x (smallL h), ih (smallR' h)⟩, .inl rfl⟩)))
  | ex x _ ih =>
    exact (cl.step h).2 (.inr (.inr (.inr ⟨⟨cl.term x (smallL h), ih (smallR' h)⟩, .inr rfl⟩)))

private theorem finite_graph (P : Nat → Nat → Prop) (B : Nat) :
    ∃ s, s < 2 ^ Code.cons B B ∧ ∀ c a, c+a < B → (mark s c a ↔ P c a) := by
  obtain ⟨s, hs, h⟩ := bit_comprehension (fun j => P (Code.head j) (Code.tail j)) (Code.cons B B)
  refine ⟨s, hs, fun c a hca => ?_⟩
  have hcb : Code.cons c a < Code.cons B B :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (by omega) (Nat.two_pow_pos _)
  simpa only [mark, Code.head_cons, Code.tail_cons] using h (Code.cons c a) hcb

theorem recognized_iff {p a : Nat} (h : p+a < B) :
    Recognized B p a ↔ ∃ q : Bd a, p = q.code := by
  constructor
  · intro r
    obtain ⟨S, hS, term⟩ := finite_graph (fun c i => ∃ t : Tm i, c = t.code) B
    obtain ⟨U, hU, bd⟩ := finite_graph (fun c i => ∃ q : Bd i, c = q.code) B
    apply (bd p a h).mp
    apply r S hS U hU
    intro c _ i _ hci x hx y hy
    have tx := term x i (by omega)
    have ty := term y i (by omega)
    have bx := bd x i (by omega)
    have by' := bd y i (by omega)
    have by1 := bd y (i+1) (by omega)
    constructor
    · intro st
      apply (term c i hci).mpr
      rcases st with e | ⟨lt,e⟩ | ⟨mx,e⟩
      · exact ⟨.zero,e⟩
      · exact ⟨.var ⟨x,lt⟩,e⟩
      obtain ⟨t,rfl⟩ := tx.mp mx
      rcases e with e | ⟨my,e⟩
      · exact ⟨.succ t,e⟩
      obtain ⟨v,rfl⟩ := ty.mp my
      rcases e with e | e | e
      · exact ⟨.add t v,e⟩
      · exact ⟨.mul t v,e⟩
      · exact ⟨.pow t v,e⟩
    · intro st
      apply (bd c i hci).mpr
      rcases st with e | ⟨⟨mx,my⟩,e⟩ | ⟨⟨mx,my⟩,e⟩ | ⟨⟨mx,my⟩,e⟩
      · exact ⟨.bot,e⟩
      · obtain ⟨t,rfl⟩ := tx.mp mx
        obtain ⟨v,rfl⟩ := ty.mp my
        exact e.elim (fun he => ⟨.eq t v,he⟩) (fun he => ⟨.lt t v,he⟩)
      · obtain ⟨f,rfl⟩ := bx.mp mx
        obtain ⟨g,rfl⟩ := by'.mp my
        exact e.elim (fun he => ⟨.imp f g,he⟩) (fun he => ⟨.conj f g,he⟩)
      · obtain ⟨t,rfl⟩ := tx.mp mx
        obtain ⟨g,rfl⟩ := by1.mp my
        exact e.elim (fun he => ⟨.all t g,he⟩) (fun he => ⟨.ex t g,he⟩)
  · rintro ⟨q,rfl⟩ S _ U _ cl
    exact cl.matrix q h

def nodeG (k : Nat) (x y : Tm n) := (Tm.num k).pair (x.pair y)
def markG (s c a : Tm n) := Bd.bit s (c.pair a)

def termStepG (s c a x y : Tm n) : Bd n :=
  .or (.eq c (nodeG 1 .zero .zero))
    (.or (.conj (.lt x a) (.eq c (nodeG 0 x .zero)))
      (.conj (markG s x a)
        (.or (.eq c (nodeG 2 x .zero))
          (.conj (markG s y a)
            (.or (.eq c (nodeG 3 x y))
              (.or (.eq c (nodeG 4 x y)) (.eq c (nodeG 5 x y))))))))

def bdStepG (s u c a x y : Tm n) : Bd n :=
  .or (.eq c (nodeG 10 .zero .zero))
    (.or (.conj (.conj (markG s x a) (markG s y a))
           (.or (.eq c (nodeG 6 x y)) (.eq c (nodeG 7 x y))))
      (.or (.conj (.conj (markG u x a) (markG u y a))
             (.or (.eq c (nodeG 8 x y)) (.eq c (nodeG 9 x y))))
        (.conj (.conj (markG s x a) (markG u y a.succ))
          (.or (.eq c (nodeG 11 x y)) (.eq c (nodeG 12 x y))))))

def closedG (B s u : Tm n) : Bd n :=
  .all B (.all B.wk
    (.imp (.lt (.add (.var 1) (.var 0)) B.wk.wk)
      (.all (.var 1) (.all (.var 2)
        (let S := s.wk.wk.wk.wk
         let U := u.wk.wk.wk.wk
         let c : Tm (n+4) := .var 3
         let a : Tm (n+4) := .var 2
         Bd.conj (.imp (termStepG S c a (.var 1) (.var 0)) (markG S c a))
                 (.imp (bdStepG S U c a (.var 1) (.var 0)) (markG U c a)))))))

def recognizedG (B p a : Tm n) : Bd n :=
  let lim := Tm.pow (.num 2) (B.pair B)
  .all lim (.all lim.wk
    (.imp (closedG B.wk.wk (.var 1) (.var 0)) (markG (.var 0) p.wk.wk a.wk.wk)))

@[simp] theorem eval_nodeG (ρ : Env n) (k : Nat) (x y : Tm n) :
    (nodeG k x y).eval ρ = node k (x.eval ρ) (y.eval ρ) := by
  simp only [nodeG, node, Tm.eval_pair, Tm.eval_num]

@[simp] theorem eval_markG (ρ : Env n) (s c a : Tm n) :
    (markG s c a).eval ρ ↔ mark (s.eval ρ) (c.eval ρ) (a.eval ρ) := by
  simp only [markG, mark, Bd.eval_bit, Tm.eval_pair]

@[simp] theorem eval_termStepG (ρ : Env n) (s c a x y : Tm n) :
    (termStepG s c a x y).eval ρ ↔ termStep (s.eval ρ) (c.eval ρ) (a.eval ρ)
      (x.eval ρ) (y.eval ρ) := by
  simp only [termStepG, termStep, Bd.eval_or, Bd.eval, Tm.eval, eval_markG, eval_nodeG]

@[simp] theorem eval_bdStepG (ρ : Env n) (s u c a x y : Tm n) :
    (bdStepG s u c a x y).eval ρ ↔ bdStep (s.eval ρ) (u.eval ρ) (c.eval ρ) (a.eval ρ)
      (x.eval ρ) (y.eval ρ) := by
  simp only [bdStepG, bdStep, Bd.eval_or, Bd.eval, Tm.eval, eval_markG, eval_nodeG]

@[simp] theorem eval_closedG (ρ : Env n) (B s u : Tm n) :
    (closedG B s u).eval ρ ↔ Closed (B.eval ρ) (s.eval ρ) (u.eval ρ) := by
  simp only [closedG, Closed, Bd.eval, Tm.eval, Tm.eval_wk, eval_termStepG,
    eval_bdStepG, eval_markG]
  rfl

@[simp] theorem eval_recognizedG (ρ : Env n) (B p a : Tm n) :
    (recognizedG B p a).eval ρ ↔ Recognized (B.eval ρ) (p.eval ρ) (a.eval ρ) := by
  simp only [recognizedG, Recognized, Bd.eval, Tm.eval, Tm.eval_num, Tm.eval_pair, Tm.eval_wk,
    eval_closedG, eval_markG]
  rfl

end Formation

variable {n : Nat}

/-- Codes are pairs of the length of the existential block and the bounded matrix.
Unused slots are permitted, as is an existential block of length zero. -/
def formG (b arity : Tm n) : Bd n :=
  let B := (b.add b).add arity
  .ex b (.ex b.wk
    (.conj (.eq b.wk.wk (.pair (.var 1) (.var 0)))
      (Formation.recognizedG B.wk.wk (.var 0) (.add arity.wk.wk (.var 1)))))

theorem formG_spec (ρ : Env n) (b arity : Tm n) :
    (formG b arity).eval ρ ↔
      ∃ (t : Nat) (p : Bd (arity.eval ρ + t)), b.eval ρ = Code.cons t p.code := by
  simp only [formG, Bd.eval, Tm.eval_wk, Tm.eval_pair, Formation.eval_recognizedG, Tm.eval]
  change (∃ t, t < b.eval ρ ∧ ∃ q, q < b.eval ρ ∧ b.eval ρ = Code.cons t q ∧
    Formation.Recognized (b.eval ρ + b.eval ρ + arity.eval ρ) q (arity.eval ρ + t)) ↔ _
  constructor
  · rintro ⟨t,ht,q,hq,hb,r⟩
    obtain ⟨p,rfl⟩ := (Formation.recognized_iff (by omega)).mp r
    exact ⟨t,p,hb⟩
  · rintro ⟨t,p,hb⟩
    have ht : t < b.eval ρ := hb.symm ▸ Code.fst_lt_cons _ _
    have hp : p.code < b.eval ρ := hb.symm ▸ Code.snd_lt_cons _ _
    exact ⟨t,ht,p.code,hp,hb,(Formation.recognized_iff (by omega)).mpr ⟨p,rfl⟩⟩

end LTF.A

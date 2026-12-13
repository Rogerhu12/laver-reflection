import LTF.A.Form
import LTF.A.Drop

/-!
# An arithmetical graph for term evaluation

Fix an assignment and a cutoff B. A finite set of pairs (code,value) is
closed if it is closed under term formation and evaluation *inside the
square [0,B)²*. All such sets must contain the proposed judgment. The
witness B accommodates every intermediate result, including operands of
products by zero or powers of exponent zero. Soundness holds for every
cutoff by instantiating closure with the actual graph restricted to the
square. These are external standard-model theorems.
-/
namespace LTF.A

namespace TEval
open Formation

def env (a : Nat) : Env (Code.length a) := fun i => Code.get a i.val

def Graph (c a v : Nat) : Prop :=
  ∃ t : Tm (Code.length a), t.code = c ∧ t.eval (env a) = v

/-- x,y are the child codes (or x is the slot of a variable), u,w the
values in the two recursive premises. -/
def Step (s a c v x y u w : Nat) : Prop :=
  (c = node 1 0 0 ∧ v = 0) ∨
  (c = node 0 x 0 ∧ x < Code.length a ∧ Code.get a x = v) ∨
  (mark s x u ∧ ((c = node 2 x 0 ∧ v = u+1) ∨
    (mark s y w ∧ ((c = node 3 x y ∧ v = u+w) ∨
                   (c = node 4 x y ∧ v = u*w) ∨
                   (c = node 5 x y ∧ v = u^w)))))

def Closed (B s a : Nat) : Prop :=
  ∀ c, c < B → ∀ v, v < B → ∀ x, x < B → ∀ y, y < B →
    ∀ u, u < B → ∀ w, w < B → Step s a c v x y u w → mark s c v

def Bounded (B c a v : Nat) : Prop :=
  c < B ∧ v < B ∧
    ∀ s, s < 2 ^ Code.cons B B → Closed B s a → mark s c v

theorem Bounded.sound {B c a v : Nat} (h : Bounded B c a v) : Graph c a v := by
  obtain ⟨s,hs,hspec⟩ := bit_comprehension
    (fun j => Graph (Code.head j) a (Code.tail j)) (Code.cons B B)
  have mem (i j : Nat) (hi : i < B) (hj : j < B) : mark s i j ↔ Graph i a j := by
    have hlt : Code.cons i j < Code.cons B B :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hi))
        (by omega) (Nat.two_pow_pos _)
    simpa only [mark, Code.head_cons, Code.tail_cons] using hspec _ hlt
  apply (mem c v h.1 h.2.1).mp
  apply h.2.2 s hs
  intro d hd z hz x hx y hy u hu w hw step
  apply (mem d z hd hz).mpr
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,hi,rfl⟩ | ⟨mx,st⟩
  · exact ⟨.zero,rfl,rfl⟩
  · exact ⟨.var ⟨x,hi⟩,rfl,rfl⟩
  obtain ⟨t,rfl,rfl⟩ := (mem x u hx hu).mp mx
  rcases st with ⟨rfl,rfl⟩ | ⟨my,e⟩
  · exact ⟨.succ t,rfl,rfl⟩
  obtain ⟨r,rfl,rfl⟩ := (mem y w hy hw).mp my
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.add t r,rfl,rfl⟩
  · exact ⟨.mul t r,rfl,rfl⟩
  · exact ⟨.pow t r,rfl,rfl⟩

private theorem eventually_of_step {a c v x y u w : Nat}
    (left : ∃ L, ∀ B, L ≤ B → Bounded B x a u)
    (right : ∃ R, ∀ B, R ≤ B → Bounded B y a w)
    (st : ∀ s, mark s x u → mark s y w → Step s a c v x y u w) :
    ∃ M, ∀ B, M ≤ B → Bounded B c a v := by
  obtain ⟨L,hl⟩ := left
  obtain ⟨R,hr⟩ := right
  refine ⟨max (max L R) (max c v + 1), ?_⟩
  intro B hB
  obtain ⟨hx,hu,ml⟩ := hl B (by omega)
  obtain ⟨hy,hw,mr⟩ := hr B (by omega)
  have hc : c < B := by omega
  have hv : v < B := by omega
  refine ⟨hc,hv,fun s hs cl => cl _ hc _ hv _ hx _ hy _ hu _ hw ?_⟩
  exact st s (ml s hs cl) (mr s hs cl)

/-- Every actual evaluation eventually belongs to every closed graph. -/
theorem complete {a : Nat} (t : Tm (Code.length a)) :
    ∃ M, ∀ B, M ≤ B → Bounded B t.code a (t.eval (env a)) := by
  induction t with
  | zero =>
    let c := (Tm.zero (n:=Code.length a)).code
    refine ⟨c+1, ?_⟩
    intro B h
    have hc : c < B := h
    have hb : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    exact ⟨hc,hb,fun s _ cl => cl _ hc _ hb _ hb _ hb _ hb _ hb (.inl ⟨rfl,rfl⟩)⟩
  | var i =>
    let c := (Tm.var i).code
    let v := Code.get a i.val
    refine ⟨max (max c v) i.val + 1, ?_⟩
    intro B h
    have hc : c < B := by omega
    have hv : v < B := by omega
    have hi : i.val < B := by omega
    have hb : 0 < B := by omega
    exact ⟨hc,hv,fun s _ cl => cl _ hc _ hv _ hi _ hb _ hb _ hb
      (.inr (.inl ⟨rfl,i.isLt,rfl⟩))⟩
  | succ _ ih =>
    exact eventually_of_step ih ih fun _ mx _ => .inr (.inr ⟨mx,.inl ⟨rfl,rfl⟩⟩)
  | add _ _ ih jh =>
    exact eventually_of_step ih jh fun _ mx my =>
      .inr (.inr ⟨mx,.inr ⟨my,.inl ⟨rfl,rfl⟩⟩⟩)
  | mul _ _ ih jh =>
    exact eventually_of_step ih jh fun _ mx my =>
      .inr (.inr ⟨mx,.inr ⟨my,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)
  | pow _ _ ih jh =>
    exact eventually_of_step ih jh fun _ mx my =>
      .inr (.inr ⟨mx,.inr ⟨my,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)

variable {n : Nat}

def stepG (s a c v x y u w : Tm n) : Bd n :=
  .or (.conj (.eq c (nodeG 1 .zero .zero)) (.eq v .zero))
   (.or (.conj (.eq c (nodeG 0 x .zero)) (getG a x v))
     (.conj (markG s x u)
       (.or (.conj (.eq c (nodeG 2 x .zero)) (.eq v u.succ))
         (.conj (markG s y w)
           (.or (.conj (.eq c (nodeG 3 x y)) (.eq v (u.add w)))
             (.or (.conj (.eq c (nodeG 4 x y)) (.eq v (u.mul w)))
                  (.conj (.eq c (nodeG 5 x y)) (.eq v (u.pow w)))))))))

def closedG (B s a : Tm n) : Bd n :=
  .all B (.all B.wk (.all B.wk.wk (.all B.wk.wk.wk
    (.all B.wk.wk.wk.wk (.all B.wk.wk.wk.wk.wk
      (let S := s.wk.wk.wk.wk.wk.wk
       let A := a.wk.wk.wk.wk.wk.wk
       Bd.imp (stepG S A (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
              (markG S (.var 5) (.var 4))))))))

def boundedG (B c a v : Tm n) : Bd n :=
  .conj (.lt c B) (.conj (.lt v B)
    (.all (.pow (.num 2) (B.pair B))
      (.imp (closedG B.wk (.var 0) a.wk) (markG (.var 0) c.wk v.wk))))

theorem eval_stepG (ρ : Env n) (s a c v x y u w : Tm n) :
    (stepG s a c v x y u w).eval ρ ↔
      Step (s.eval ρ) (a.eval ρ) (c.eval ρ) (v.eval ρ)
        (x.eval ρ) (y.eval ρ) (u.eval ρ) (w.eval ρ) := by
  simp only [stepG, Step, Bd.eval_or, Bd.eval, eval_nodeG, Tm.eval, getG_spec, eval_markG]

theorem eval_closedG (ρ : Env n) (B s a : Tm n) :
    (closedG B s a).eval ρ ↔ Closed (B.eval ρ) (s.eval ρ) (a.eval ρ) := by
  simp only [closedG, Closed, Bd.eval, Tm.eval, Tm.eval_wk, eval_stepG, eval_markG]
  rfl

theorem eval_boundedG (ρ : Env n) (B c a v : Tm n) :
    (boundedG B c a v).eval ρ ↔ Bounded (B.eval ρ) (c.eval ρ) (a.eval ρ) (v.eval ρ) := by
  simp only [boundedG, Bounded, Bd.eval, Tm.eval, Tm.eval_num, Tm.eval_pair, Tm.eval_wk,
    Fin.cases_zero, eval_closedG, eval_markG]

end TEval

variable {n : Nat}

/-- A single existential quantifier over a bounded matrix. -/
def termG (c a v : Tm n) : Fm n :=
  .ex (TEval.boundedG (.var 0) c.wk a.wk v.wk).toFm

theorem termG_spec (ρ : Env n) (c a v : Tm n) :
    (termG c a v).eval ρ ↔
      ∃ t : Tm (Code.length (a.eval ρ)), t.code = c.eval ρ ∧
        t.eval (fun i => Code.get (a.eval ρ) i.val) = v.eval ρ := by
  simp only [termG, Fm.eval, Bd.eval_toFm, TEval.eval_boundedG, Tm.eval_wk, Tm.eval,
    Fin.cases_zero]
  constructor
  · rintro ⟨_,h⟩
    exact h.sound
  · rintro ⟨t,hc,hv⟩
    obtain ⟨M,hM⟩ := TEval.complete t
    rw [← hc, ← hv]
    exact ⟨M,hM M (Nat.le_refl _)⟩

end LTF.A

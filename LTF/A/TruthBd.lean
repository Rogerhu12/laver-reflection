import LTF.A.TermGraph
import LTF.A.Block

/-!
# The partial truth graph for bounded formulas

A finite square of pairs (syntax code, assignment) carries two sets. The
first set records which answers are already known. The second gives the
answer for each known pair. Closure requires the answer prescribed by
the immediate constituents as soon as those are known. Quantifiers require
all assignments through the endpoint, so a child is checked even at a
zero bound. The endpoint itself does not enter the truth test.

The arithmetic formula asks for a square large enough that every closed
pair of sets gives the positive answer at the root. Standard-number
correctness is proved below. Closure has a genuine instance at every
cutoff, so the universal condition never succeeds vacuously.
-/
namespace LTF.A
namespace BEval
open Formation
variable {n : Nat}

def Valid (c a : Nat) : Prop :=
  ∃ p : Bd (Code.length a), p.code = c

def TrueAt (c a : Nat) : Prop :=
  ∃ p : Bd (Code.length a), p.code = c ∧ p.eval (readEnv a)

def Value (s u c a : Nat) (P : Prop) := mark s c a ∧ (mark u c a ↔ P)
def Rule (B s u c a : Nat) (P : Prop) := c < B → Value s u c a P

def Atomic (B s u a x y : Nat) : Prop :=
  ∀ v w, TEval.Bounded B x a v → TEval.Bounded B y a w →
    Rule B s u (node 6 x y) a (v = w) ∧ Rule B s u (node 7 x y) a (v < w)

def Binary (B s u a x y : Nat) : Prop :=
  mark s x a → mark s y a →
    Rule B s u (node 8 x y) a (mark u x a → mark u y a) ∧
    Rule B s u (node 9 x y) a (mark u x a ∧ mark u y a)

def Binder (B s u a x y : Nat) : Prop :=
  ∀ v, TEval.Bounded B x a v →
    (∀ i, i < v+1 → Code.cons i a < B ∧ mark s y (Code.cons i a)) →
      Rule B s u (node 11 x y) a (∀ i, i < v → mark u y (Code.cons i a)) ∧
      Rule B s u (node 12 x y) a (∃ i, i < v ∧ mark u y (Code.cons i a))

def Closed (B s u : Nat) : Prop :=
  ∀ a, a < B →
    Rule B s u (node 10 0 0) a False ∧
    ∀ x, x < B → ∀ y, y < B → Atomic B s u a x y ∧ Binary B s u a x y ∧ Binder B s u a x y

def Holds (c a : Nat) : Prop :=
  ∃ B, c < B ∧ a < B ∧ ∀ s, s < 2 ^ Code.cons B B →
    ∀ u, u < 2 ^ Code.cons B B → Closed B s u → mark s c a ∧ mark u c a

private def push (i : Nat) (ρ : Env n) : Env (n+1) := Fin.cases i ρ

private theorem code_push (i : Nat) (ρ : Env n) :
    (push i ρ).code = Code.cons i ρ.code := by
  apply Code.ext
  · simp
  · intro j hj
    rw [Env.length_code] at hj
    rw [Env.get_code (push i ρ) ⟨j,hj⟩]
    cases j with
    | zero => rw [Code.get_cons_zero]; rfl
    | succ j =>
      rw [Code.get_cons_succ, Env.get_code ρ ⟨j,Nat.lt_of_succ_lt_succ hj⟩]
      rfl

private theorem term_code (ρ : Env n) (t : Tm n) :
    ∃ M, ∀ B, M ≤ B → TEval.Bounded B t.code ρ.code (t.eval ρ) := by
  generalize he : ρ.code = a
  have h : Code.length a = n := he ▸ Env.length_code ρ
  subst n
  have hr : readEnv a = ρ := funext (fun i => by
    change Code.get a i.val = _
    exact (congrArg (fun k => Code.get k i.val) he.symm).trans (ρ.get_code i))
  rw [← hr]
  exact TEval.complete t

private theorem trueAt_code (ρ : Env n) (p : Bd n) : TrueAt p.code ρ.code ↔ p.eval ρ := by
  generalize he : ρ.code = a
  have h : Code.length a = n := he ▸ Env.length_code ρ
  subst n
  have hr : readEnv a = ρ := funext (fun i => by
    change Code.get a i.val = _
    exact (congrArg (fun k => Code.get k i.val) he.symm).trans (ρ.get_code i))
  simp [TrueAt, hr]

private theorem square (P : Nat → Nat → Prop) (B : Nat) :
    ∃ s, s < 2 ^ Code.cons B B ∧ ∀ c a, c < B → a < B → (mark s c a ↔ P c a) := by
  obtain ⟨s, hs, h⟩ := bit_comprehension (fun j => P (Code.head j) (Code.tail j)) (Code.cons B B)
  refine ⟨s, hs, fun c a hc ha => ?_⟩
  have hcb : Code.cons c a < Code.cons B B :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (by omega) (Nat.two_pow_pos _)
  simpa only [mark, Code.head_cons, Code.tail_cons] using h (Code.cons c a) hcb

private theorem semantic {B s u : Nat}
    (known : ∀ c a, c < B → a < B → (mark s c a ↔ Valid c a))
    (truth : ∀ c a, c < B → a < B → (mark u c a ↔ TrueAt c a)) : Closed B s u := by
  intro a ha
  have force (p : Bd (Code.length a)) (P : Prop) (e : p.eval (readEnv a) ↔ P) :
      Rule B s u p.code a P := by
    intro hp
    refine ⟨(known _ _ hp ha).mpr ⟨p,rfl⟩, (truth _ _ hp ha).trans ?_⟩
    simpa only [code_readEnv] using (trueAt_code (readEnv a) p).trans e
  refine ⟨force .bot False Iff.rfl, ?_⟩
  intro x hx y hy
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ e f
    obtain ⟨t,rfl,rfl⟩ := e.sound
    obtain ⟨r,rfl,rfl⟩ := f.sound
    exact ⟨force (.eq t r) _ Iff.rfl, force (.lt t r) _ Iff.rfl⟩
  · intro mx my
    obtain ⟨p,rfl⟩ := (known _ _ hx ha).mp mx
    obtain ⟨q,rfl⟩ := (known _ _ hy ha).mp my
    have ep := trueAt_code (readEnv a) p
    have eq := trueAt_code (readEnv a) q
    rw [code_readEnv] at ep eq
    rw [(truth _ _ hx ha).trans ep, (truth _ _ hy ha).trans eq]
    exact ⟨force (.imp p q) _ Iff.rfl,force (.conj p q) _ Iff.rfl⟩
  · intro v e h
    obtain ⟨t,rfl,rfl⟩ := e.sound
    obtain ⟨h0,m0⟩ := h 0 (Nat.zero_lt_succ _)
    have hval := (known _ _ hy h0).mp m0
    unfold Valid at hval
    rw [Code.length_cons] at hval
    obtain ⟨p,rfl⟩ := hval
    have ev (i : Nat) (hi : i < t.eval (readEnv a)) :
        mark u p.code (Code.cons i a) ↔ p.eval (push i (readEnv a)) := by
      apply (truth _ _ hy (h i (Nat.lt_succ_of_lt hi)).1).trans
      simpa only [code_push, code_readEnv] using trueAt_code (push i (readEnv a)) p
    constructor
    · apply force (.all t p)
      exact ⟨fun f i hi => (ev i hi).mpr (f i hi),fun f i hi => (ev i hi).mp (f i hi)⟩
    · apply force (.ex t p)
      exact ⟨fun ⟨i,hi,m⟩ => ⟨i,hi,(ev i hi).mpr m⟩,fun ⟨i,hi,m⟩ => ⟨i,hi,(ev i hi).mp m⟩⟩

theorem sound {c a : Nat} (h : Holds c a) : TrueAt c a := by
  obtain ⟨B,hc,ha,h⟩ := h
  obtain ⟨s,hs,known⟩ := square Valid B
  obtain ⟨u,hu,truth⟩ := square TrueAt B
  exact (truth _ _ hc ha).mp (h s hs u hu (semantic known truth)).2

private def Eventually (c a : Nat) (P : Prop) : Prop :=
  ∃ M, ∀ B, M ≤ B → c < B ∧ a < B ∧ ∀ s u, Closed B s u → Value s u c a P

private theorem finite_max (P : Nat → Nat → Prop) (v : Nat)
    (h : ∀ i, ∃ M, ∀ B, M ≤ B → P i B) :
    ∃ M, ∀ B, M ≤ B → ∀ i, i < v → P i B := by
  induction v with
  | zero => exact ⟨0,fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ v ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := h v
    refine ⟨max m n, ?_⟩
    intro B hB i hi
    by_cases e : i = v
    · subst i; exact hn B (by omega)
    · exact hm B (by omega) i (by omega)

private theorem atom {c : Nat} {P : Prop} (ρ : Env n) (t r : Tm n)
    (st : ∀ B s u, TEval.Bounded B t.code ρ.code (t.eval ρ) →
      TEval.Bounded B r.code ρ.code (r.eval ρ) → Atomic B s u ρ.code t.code r.code → Rule B s u c ρ.code P) :
    Eventually c ρ.code P := by
  obtain ⟨l,hl⟩ := term_code ρ t
  obtain ⟨m,hm⟩ := term_code ρ r
  refine ⟨max (max l m) (max (max c ρ.code) (max t.code r.code) + 1), ?_⟩
  intro B hB
  refine ⟨by omega,by omega,?_⟩
  intro s u cl
  exact st B s u (hl B (by omega)) (hm B (by omega)) ((cl _ (by omega)).2 _ (by omega) _ (by omega)).1 (by omega)

private theorem binary {a c x y : Nat} {P Q R : Prop}
    (left : Eventually x a P) (right : Eventually y a Q)
    (st : ∀ B s u, Binary B s u a x y → Value s u x a P → Value s u y a Q → Rule B s u c a R) :
    Eventually c a R := by
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := right
  refine ⟨max (max l r) (c+1), ?_⟩
  intro B hB
  obtain ⟨hx,ha,mx⟩ := hl B (by omega)
  obtain ⟨hy,_,my⟩ := hr B (by omega)
  refine ⟨by omega,ha,?_⟩
  intro s u cl
  exact st B s u ((cl _ ha).2 x hx y hy).2.1 (mx s u cl) (my s u cl) (by omega)

private theorem binder {c : Nat} {R : Prop} (ρ : Env n) (t : Tm n) (p : Bd (n+1))
    (ih : ∀ σ : Env (n+1), Eventually p.code σ.code (p.eval σ))
    (st : ∀ B s u, TEval.Bounded B t.code ρ.code (t.eval ρ) → Binder B s u ρ.code t.code p.code →
      (∀ i, i < t.eval ρ+1 → Code.cons i ρ.code < B ∧ mark s p.code (Code.cons i ρ.code)) →
      (∀ i, i < t.eval ρ → (mark u p.code (Code.cons i ρ.code) ↔ p.eval (push i ρ))) →
      Rule B s u c ρ.code R) :
    Eventually c ρ.code R := by
  obtain ⟨m,hm⟩ := finite_max (fun i B =>
    p.code < B ∧ (push i ρ).code < B ∧
    ∀ s u, Closed B s u → Value s u p.code (push i ρ).code (p.eval (push i ρ)))
    (t.eval ρ + 1) (fun i => ih (push i ρ))
  obtain ⟨l,hl⟩ := term_code ρ t
  refine ⟨max (max l m) (max (max c ρ.code) t.code + 1), ?_⟩
  intro B hB
  have h := hm B (by omega)
  simp only [code_push] at h
  refine ⟨by omega,by omega,?_⟩
  intro s u cl
  apply st B s u (hl B (by omega)) ((cl _ (by omega)).2 _ (by omega) _ (h 0 (Nat.zero_lt_succ _)).1).2.2
  · intro i hi
    exact ⟨(h i hi).2.1, ((h i hi).2.2 s u cl).1⟩
  · intro i hi
    exact ((h i (Nat.lt_succ_of_lt hi)).2.2 s u cl).2
  · omega

private theorem complete (p : Bd n) (ρ : Env n) : Eventually p.code ρ.code (p.eval ρ) := by
  induction p with
  | bot =>
    let c := node 10 0 0
    refine ⟨max c ρ.code + 1, ?_⟩
    intro B hB
    have hc : c < B := by omega
    have ha : ρ.code < B := by omega
    exact ⟨hc,ha,fun _ _ cl => (cl ρ.code ha).1 hc⟩
  | eq t r => exact atom ρ t r fun _ _ _ e f h => (h _ _ e f).1
  | lt t r => exact atom ρ t r fun _ _ _ e f h => (h _ _ e f).2
  | imp p q ih jh =>
    apply binary (ih ρ) (jh ρ)
    intro B s u h l r
    have f := (h l.1 r.1).1
    rw [l.2,r.2] at f
    exact f
  | conj p q ih jh =>
    apply binary (ih ρ) (jh ρ)
    intro B s u h l r
    have f := (h l.1 r.1).2
    rw [l.2,r.2] at f
    exact f
  | all t p ih =>
    apply binder ρ t p ih
    intro B s u e h known ev hc
    obtain ⟨m,f⟩ := (h _ e known).1 hc
    exact ⟨m,f.trans ⟨fun a i hi => (ev i hi).mp (a i hi),fun a i hi => (ev i hi).mpr (a i hi)⟩⟩
  | ex t p ih =>
    apply binder ρ t p ih
    intro B s u e h known ev hc
    obtain ⟨m,f⟩ := (h _ e known).2 hc
    exact ⟨m,f.trans ⟨fun ⟨i,hi,g⟩ => ⟨i,hi,(ev i hi).mp g⟩,fun ⟨i,hi,g⟩ => ⟨i,hi,(ev i hi).mpr g⟩⟩⟩

theorem holds_iff (ρ : Env n) (p : Bd n) : Holds p.code ρ.code ↔ p.eval ρ := by
  constructor
  · intro h; exact (trueAt_code ρ p).mp (sound h)
  · intro h
    obtain ⟨m,hm⟩ := complete p ρ
    obtain ⟨hc,ha,f⟩ := hm m (Nat.le_refl _)
    exact ⟨m,hc,ha,fun s _ u _ cl => ⟨(f s u cl).1,(f s u cl).2.mpr h⟩⟩

/-- A rule stores both a definedness bit and a truth bit. -/
def ruleG (B s u c a : Tm n) (P : Bd n) : Bd n :=
  let q := markG u c a
  .imp (.lt c B) (.conj (markG s c a) (.conj (.imp q P) (.imp P q)))

def atomicG (B s u a x y : Tm n) : Bd n :=
  .all B (.all B.wk
    (let b := B.wk.wk
     let z := a.wk.wk
     let t := s.wk.wk
     let f := u.wk.wk
     let l := x.wk.wk
     let r := y.wk.wk
     let v : Tm (n+2) := .var 1
     let w : Tm (n+2) := .var 0
     Bd.imp (TEval.boundedG b l z v)
       (.imp (TEval.boundedG b r z w)
         (.conj (ruleG b t f (nodeG 6 l r) z (.eq v w))
           (ruleG b t f (nodeG 7 l r) z (.lt v w))))))

def binaryG (B s u a x y : Tm n) : Bd n :=
  let l := markG u x a
  let r := markG u y a
  .imp (markG s x a) (.imp (markG s y a)
    (.conj (ruleG B s u (nodeG 8 x y) a (.imp l r))
           (ruleG B s u (nodeG 9 x y) a (.conj l r))))

def binderG (B s u a x y : Tm n) : Bd n :=
  .all B
    (let b := B.wk
     let z := a.wk
     let t := s.wk
     let f := u.wk
     let l := x.wk
     let r := y.wk
     let v : Tm (n+1) := .var 0
     let zi : Tm (n+2) := .pair (.var 0) z.wk
     let child := markG f.wk r.wk zi
     Bd.imp (TEval.boundedG b l z v)
       (.imp (.all v.succ (.conj (.lt zi b.wk) (markG t.wk r.wk zi)))
         (.conj (ruleG b t f (nodeG 11 l r) z (.all v child))
           (ruleG b t f (nodeG 12 l r) z (.ex v child)))))

def closedG (B s u : Tm n) : Bd n :=
  .all B
    (.conj (ruleG B.wk s.wk u.wk (nodeG 10 .zero .zero) (.var 0) .bot)
      (.all B.wk (.all B.wk.wk
        (let b := B.wk.wk.wk
         let t := s.wk.wk.wk
         let f := u.wk.wk.wk
         let a : Tm (n+3) := .var 2
         let x : Tm (n+3) := .var 1
         let y : Tm (n+3) := .var 0
         Bd.conj (atomicG b t f a x y) (.conj (binaryG b t f a x y) (binderG b t f a x y))))))

def boundedG (B c a : Tm n) : Bd n :=
  let lim := Tm.pow (.num 2) (B.pair B)
  .conj (.lt c B) (.conj (.lt a B) (.all lim (.all lim.wk
    (.imp (closedG B.wk.wk (.var 1) (.var 0))
      (.conj (markG (.var 1) c.wk.wk a.wk.wk) (markG (.var 0) c.wk.wk a.wk.wk))))))

theorem eval_ruleG (ρ : Env n) (B s u c a : Tm n) (P : Bd n) :
    (ruleG B s u c a P).eval ρ ↔
      Rule (B.eval ρ) (s.eval ρ) (u.eval ρ) (c.eval ρ) (a.eval ρ) (P.eval ρ) := by
  simp only [ruleG, Rule, Value, Bd.eval, eval_markG, iff_iff_implies_and_implies]

theorem eval_atomicG (ρ : Env n) (B s u a x y : Tm n) :
    (atomicG B s u a x y).eval ρ ↔
      Atomic (B.eval ρ) (s.eval ρ) (u.eval ρ) (a.eval ρ) (x.eval ρ) (y.eval ρ) := by
  simp only [atomicG, Atomic, Bd.eval, eval_ruleG, TEval.eval_boundedG,
    Tm.eval_wk, Tm.eval, eval_nodeG]
  constructor
  · intro h v w e f
    exact h v e.2.1 w f.2.1 e f
  · intro h v _ w _ e f
    exact h v w e f

theorem eval_binaryG (ρ : Env n) (B s u a x y : Tm n) :
    (binaryG B s u a x y).eval ρ ↔
      Binary (B.eval ρ) (s.eval ρ) (u.eval ρ) (a.eval ρ) (x.eval ρ) (y.eval ρ) := by
  simp only [binaryG, Binary, Bd.eval, eval_ruleG, eval_markG, eval_nodeG]

theorem eval_binderG (ρ : Env n) (B s u a x y : Tm n) :
    (binderG B s u a x y).eval ρ ↔
      Binder (B.eval ρ) (s.eval ρ) (u.eval ρ) (a.eval ρ) (x.eval ρ) (y.eval ρ) := by
  simp only [binderG, Binder, Bd.eval, eval_ruleG, TEval.eval_boundedG, Tm.eval_wk,
    Tm.eval, Tm.eval_pair, eval_nodeG, eval_markG]
  constructor
  · intro h v e
    exact h v e.2.1 e
  · intro h v _ e
    exact h v e

theorem eval_closedG (ρ : Env n) (B s u : Tm n) :
    (closedG B s u).eval ρ ↔ Closed (B.eval ρ) (s.eval ρ) (u.eval ρ) := by
  simp only [closedG, Closed, Bd.eval, Tm.eval, Tm.eval_wk, eval_atomicG,
    eval_binaryG, eval_binderG, eval_ruleG, eval_nodeG]
  rfl

theorem eval_boundedG (ρ : Env n) (B c a : Tm n) :
    (boundedG B c a).eval ρ ↔
      c.eval ρ < B.eval ρ ∧ a.eval ρ < B.eval ρ ∧
      ∀ s, s < 2 ^ Code.cons (B.eval ρ) (B.eval ρ) →
      ∀ u, u < 2 ^ Code.cons (B.eval ρ) (B.eval ρ) →
        Closed (B.eval ρ) s u → mark s (c.eval ρ) (a.eval ρ) ∧ mark u (c.eval ρ) (a.eval ρ) := by
  simp only [boundedG, Bd.eval, Tm.eval, Tm.eval_wk, Tm.eval_pair, Tm.eval_num,
    eval_closedG, eval_markG]
  rfl

end BEval

variable {n : Nat}

/-- Truth for a bounded matrix, as an existential formula with bounded body. -/
def truthBdG (c a : Tm n) : Fm n :=
  .ex (BEval.boundedG (.var 0) c.wk a.wk).toFm

theorem truthBdG_trueAt (ρ : Env n) (c a : Tm n) :
    (truthBdG c a).eval ρ ↔ BEval.TrueAt (c.eval ρ) (a.eval ρ) := by
  simp only [truthBdG, Fm.eval, Bd.eval_toFm, BEval.eval_boundedG, Tm.eval,
    Tm.eval_wk, Fin.cases_zero]
  change BEval.Holds (c.eval ρ) (a.eval ρ) ↔ _
  constructor
  · exact BEval.sound
  · rintro ⟨p,hc,e⟩
    rw [← hc]
    simpa only [code_readEnv] using (BEval.holds_iff (readEnv (a.eval ρ)) p).mpr e

theorem truthBdG_spec (ρ : Env n) (c a : Tm n) (p : Bd (Code.length (a.eval ρ)))
    (h : p.code = c.eval ρ) :
    (truthBdG c a).eval ρ ↔ p.eval (readEnv (a.eval ρ)) := by
  rw [truthBdG_trueAt, ← h]
  simp [BEval.TrueAt]

end LTF.A

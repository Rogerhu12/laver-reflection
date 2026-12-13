import LTF.C.Satisfaction

/-!
A binary relation calculus for elementary maps. A tuple of arbitrary finite
length fits in the same domain using nested Kuratowski pairs. Thus the range
of each satisfaction table lies in the power set of one fixed square.
-/
namespace LTF.C.Sat

inductive Expr
  | eq | mem | fst | snd
  | neg (p : Expr)
  | and (p q : Expr)
  | conv (p : Expr)
  | comp (p q : Expr)

variable {U : Type} {n : Nat}

def den (mem : U → U → Prop) (pair : U → U → U) (D : U → Prop) : Expr → U → U → Prop
  | .eq, a, b => a = b
  | .mem, a, b => mem a b
  | .fst, a, b => ∃ y, D y ∧ a = pair b y
  | .snd, a, b => ∃ y, D y ∧ a = pair y b
  | .neg p, a, b => ¬ den mem pair D p a b
  | .and p q, a, b => den mem pair D p a b ∧ den mem pair D q a b
  | .conv p, a, b => den mem pair D p b a
  | .comp p q, a, b => ∃ y, D y ∧ den mem pair D p a y ∧ den mem pair D q y b

structure BinElem (mem : U → U → Prop) (pair : U → U → U) (D E : U → Prop) (f : U → U) : Prop where
  maps : ∀ ⦃x⦄, D x → E (f x)
  pres : ∀ (p : Expr) ⦃a b⦄, D a → D b → (den mem pair D p a b ↔ den mem pair E p (f a) (f b))

def Unordered (mem : U → U → Prop) (z x y : U) := ∀ w, mem w z ↔ w = x ∨ w = y

structure PairDomain (mem : U → U → Prop) (pair : U → U → U) (D : U → Prop) : Prop where
  trans : ∀ a, D a → ∀ x, mem x a → D x
  closed : ∀ x y, D x → D y → D (pair x y)
  inj : ∀ {x y z w}, pair x y = pair z w → x = z ∧ y = w
  kur : ∀ z x y, z = pair x y ↔ ∃ s t, Unordered mem s x x ∧ Unordered mem t x y ∧ Unordered mem z s t

variable {mem : U → U → Prop} {pair : U → U → U} {D E : U → Prop} {f : U → U}

/- First direction: compile each binary expression to pure membership. -/

def Form.or (p q : Form n) : Form n := .neg (.and (.neg p) (.neg q))

def Form.unordered (z x y : Fin n) : Form n :=
  .neg (.ex (.neg (.iff (.mem 0 z.succ) (.or (.eq 0 x.succ) (.eq 0 y.succ)))))

def Form.kuratowski (z x y : Fin n) : Form n :=
  .ex (.ex (.and (.unordered (Fin.succ 0) x.succ.succ x.succ.succ)
      (.and (.unordered 0 x.succ.succ y.succ.succ)
            (.unordered z.succ.succ (Fin.succ 0) 0))))

theorem eval_unordered (d : PairDomain mem pair D) (z x y : Fin n)
    (s : Fin n → U) (hs : ∀ i, D (s i)) :
    eval mem D (.unordered z x y) s ↔ Unordered mem (s z) (s x) (s y) := by
  simp only [Form.unordered, eval, eval_iff, Form.or, push_zero, push_succ, not_exists,
    not_and, Classical.not_not]
  constructor
  · intro h w
    by_cases hw : D w
    · have := h w hw
      grind
    · exact iff_of_false (fun hz => hw (d.trans _ (hs z) w hz))
        (fun hxy => hw (hxy.elim (fun h => h.symm ▸ hs x) (fun h => h.symm ▸ hs y)))
  · intro h w _
    have := h w
    grind

theorem eval_kuratowski (d : PairDomain mem pair D) (z x y : Fin n)
    (s : Fin n → U) (hs : ∀ i, D (s i)) :
    eval mem D (.kuratowski z x y) s ↔ s z = pair (s x) (s y) := by
  rw [Form.kuratowski, eval, d.kur]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [eval] at h
    obtain ⟨b, hb, h⟩ := h
    have hbs := push_range hb (push_range ha hs)
    refine ⟨a, b, ?_⟩
    simpa only [eval, eval_unordered d _ _ _ _ hbs, push_zero, push_succ] using h
  · rintro ⟨a, b, h₁, h₂, h₃⟩
    have ha := d.trans _ (hs z) a ((h₃ a).mpr (.inl rfl))
    have hb := d.trans _ (hs z) b ((h₃ b).mpr (.inr rfl))
    have hbs := push_range hb (push_range ha hs)
    refine ⟨a, ha, b, hb, ?_⟩
    simpa only [eval, eval_unordered d _ _ _ _ hbs, push_zero, push_succ] using
      And.intro h₁ (And.intro h₂ h₃)

def toPure : {n : Nat} → Expr → Fin n → Fin n → Form n
  | _, .eq, a, b => .eq a b
  | _, .mem, a, b => .mem a b
  | _, .fst, a, b => .ex (.kuratowski a.succ b.succ 0)
  | _, .snd, a, b => .ex (.kuratowski a.succ 0 b.succ)
  | _, .neg p, a, b => .neg (toPure p a b)
  | _, .and p q, a, b => .and (toPure p a b) (toPure q a b)
  | _, .conv p, a, b => toPure p b a
  | _, .comp p q, a, b => .ex (.and (toPure p a.succ 0) (toPure q 0 b.succ))

theorem eval_toPure (d : PairDomain mem pair D) (p : Expr) (a b : Fin n)
    (s : Fin n → U) (hs : ∀ i, D (s i)) :
    eval mem D (toPure p a b) s ↔ den mem pair D p (s a) (s b) := by
  induction p generalizing n with
  | eq | mem => rfl
  | neg _ ih => exact not_congr (ih a b s hs)
  | and _ _ ih jh => exact and_congr (ih a b s hs) (jh a b s hs)
  | conv _ ih => exact ih b a s hs
  | fst | snd =>
    rw [toPure, eval, den]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    rw [eval_kuratowski d _ _ _ _ (push_range hx hs), push_zero, push_succ, push_succ]
  | comp _ _ ih jh =>
    rw [toPure, eval, den]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    rw [eval, ih _ _ _ (push_range hx hs), jh _ _ _ (push_range hx hs),
      push_zero, push_succ, push_succ]

theorem Elem.binary (h : Elem mem D E f) (d : PairDomain mem pair D) (e : PairDomain mem pair E) :
    BinElem mem pair D E f := by
  refine ⟨h.maps, ?_⟩
  intro p a b ha hb
  have hh := h.pres (toPure p 0 (Fin.succ 0)) (two a b) (two_range ha hb)
  rw [eval_toPure d _ _ _ _ (two_range ha hb),
      eval_toPure e _ _ _ (f ∘ two a b) (fun i => h.maps (two_range ha hb i))] at hh
  simpa only [Function.comp_apply, two, push_zero, push_succ] using hh

/- Reverse direction: nested tuples, coordinate lookups, and diagonal tests. -/

def pack (pair : U → U → U) (z : U) : {n : Nat} → (Fin n → U) → U
  | 0, _ => z
  | _+1, s => pair (s 0) (pack pair z (s ∘ Fin.succ))

theorem pack_push (z x : U) (s : Fin n → U) :
    pack pair z (push x s) = pair x (pack pair z s) := by
  simp [pack, Function.comp_def]

theorem pack_mem (d : PairDomain mem pair D) {z : U} (hz : D z)
    {s : Fin n → U} (hs : ∀ i, D (s i)) : D (pack pair z s) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact d.closed _ _ (hs 0) (ih (s := s ∘ Fin.succ) (fun i => hs i.succ))

theorem BinElem.map_pair (h : BinElem mem pair D E f) (d : PairDomain mem pair D)
    (e : PairDomain mem pair E) {x y : U} (hx : D x) (hy : D y) :
    f (pair x y) = pair (f x) (f y) := by
  have hp := d.closed _ _ hx hy
  obtain ⟨b, _, hb⟩ := (h.pres .fst hp hx).mp ⟨y, hy, rfl⟩
  obtain ⟨a, _, ha⟩ := (h.pres .snd hp hy).mp ⟨x, hx, rfl⟩
  exact hb.trans (congrArg (pair (f x)) (e.inj (hb.symm.trans ha)).2)

theorem BinElem.map_pack (h : BinElem mem pair D E f) (d : PairDomain mem pair D)
    (e : PairDomain mem pair E) {z : U} (hz : D z) {s : Fin n → U} (hs : ∀ i, D (s i)) :
    f (pack pair z s) = pack pair (f z) (f ∘ s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : ∀ i, D ((s ∘ Fin.succ) i) := fun i => hs i.succ
    rw [pack, pack, h.map_pair d e (hs 0) (pack_mem d hz ht), ih ht]
    rfl

def lookup : {n : Nat} → Fin n → Expr
  | 0, i => Fin.elim0 i
  | _+1, i => Fin.cases .fst (fun j => .comp .snd (lookup j)) i

theorem den_lookup (d : PairDomain mem pair D) {z : U} (hz : D z)
    {s : Fin n → U} (hs : ∀ i, D (s i)) (i : Fin n) (x : U) :
    den mem pair D (lookup i) (pack pair z s) x ↔ s i = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have ht : ∀ i, D ((s ∘ Fin.succ) i) := fun i => hs i.succ
    cases i using Fin.cases with
    | zero =>
      rw [lookup, Fin.cases_zero, den, pack]
      exact ⟨fun ⟨_, _, h⟩ => (d.inj h).1, fun h => ⟨_, pack_mem d hz ht, by rw [h]⟩⟩
    | succ j =>
      rw [lookup, Fin.cases_succ, den, pack]
      constructor
      · rintro ⟨w, _, ⟨y, _, he⟩, hw⟩
        rw [← (d.inj he).2] at hw
        exact (ih ht j).mp hw
      · intro h
        exact ⟨_, pack_mem d hz ht, ⟨_, hs 0, rfl⟩, (ih ht j).mpr h⟩

def binary : {n : Nat} → Form n → Expr
  | _, .eq i j => .comp (lookup i) (.conv (lookup j))
  | _, .mem i j => .comp (lookup i) (.comp .mem (.conv (lookup j)))
  | _, .neg p => .neg (binary p)
  | _, .and p q => .and (binary p) (binary q)
  | _, .ex p => .comp (.conv .snd) (.comp (.and .eq (binary p)) .snd)

theorem den_binary (d : PairDomain mem pair D) {z : U} (hz : D z)
    (p : Form n) (s : Fin n → U) (hs : ∀ i, D (s i)) :
    den mem pair D (binary p) (pack pair z s) (pack pair z s) ↔ eval mem D p s := by
  induction p with
  | eq i j =>
    simp only [binary, den, den_lookup d hz hs, eval]
    exact ⟨fun ⟨_, _, hi, hj⟩ => hi.trans hj.symm, fun h => ⟨_, hs j, h, rfl⟩⟩
  | mem i j =>
    simp only [binary, den, den_lookup d hz hs, eval]
    exact ⟨fun ⟨_, _, rfl, _, _, hm, rfl⟩ => hm, fun h => ⟨_, hs i, rfl, _, hs j, h, rfl⟩⟩
  | neg p ih => exact not_congr (ih s hs)
  | and p q ih jh => exact and_congr (ih s hs) (jh s hs)
  | ex p ih =>
    simp only [binary, den, eval]
    constructor
    · rintro ⟨_, _, ⟨x, hx, rfl⟩, _, _, ⟨rfl, hp⟩, _⟩
      rw [← pack_push (pair := pair) z x s] at hp
      exact ⟨x, hx, (ih _ (push_range hx hs)).mp hp⟩
    · rintro ⟨x, hx, h⟩
      have hp := (ih _ (push_range hx hs)).mpr h
      rw [pack_push] at hp
      have hh := d.closed _ _ hx (pack_mem d hz hs)
      exact ⟨_, hh, ⟨x, hx, rfl⟩, _, hh, ⟨rfl, hp⟩, ⟨x, hx, rfl⟩⟩

theorem bin_iff (d : PairDomain mem pair D) (e : PairDomain mem pair E) (nonempty : ∃ x, D x) :
    BinElem mem pair D E f ↔ Elem mem D E f := by
  refine ⟨fun h => ⟨h.maps, ?_⟩, fun h => h.binary d e⟩
  intro n p s hs
  obtain ⟨z, hz⟩ := nonempty
  have hh := h.pres (binary p) (pack_mem d hz hs) (pack_mem d hz hs)
  rw [den_binary d hz p s hs, h.map_pack d e hz hs,
      den_binary e (h.maps hz) p (f ∘ s) (fun i => h.maps (hs i))] at hh
  exact hh

end LTF.C.Sat

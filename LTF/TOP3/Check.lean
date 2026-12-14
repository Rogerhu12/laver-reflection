import LTF.TOP3.RunPA
import LTF.A.HoldsCollection

/-!
# Definability of the critical prefix on names

All arithmetic quantifiers on names are guarded by the actual upper-domain
test. Only the binary invariant on the current index and value needs an
additional definability proof. Its behavior on ill-typed names is irrelevant.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.L1
open LTF.B.ArithGraph
open LTF.TOP3.Critical
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} (R : Reading a ρ r) {n : Nat}

def Detect (P : α → α → Prop) : Prop :=
  ∃ p : M → M → Prop, Definable₂ p ∧ ∀ {d b x y}, R.link d x → R.link b y → (p d b ↔ P x y)

def Name (x : (Fin n → α) → α) : Prop :=
  ∃ f : (Fin n → M) → M, DT f ∧ ∀ σ θ, (∀ i, R.link (σ i) (θ i)) → R.link (f σ) (x θ)

def Shown (P : (Fin n → α) → Prop) : Prop :=
  ∃ p : (Fin n → M) → Prop, DP p ∧ ∀ σ θ, (∀ i, R.link (σ i) (θ i)) → (p σ ↔ P θ)

theorem upperDef : Definable (fun d => sat (ext d ρ) a.upper) := by
  unfold Definable
  apply Cutoff.dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  · exact dt_const (ρ j)

theorem Name.parameter (x : α) : R.Name (n := n) (fun _ => x) := by
  obtain ⟨d,h⟩ := R.onto x
  exact ⟨_,dt_const d,fun _ _ _ => h⟩

theorem Name.slot (j : Fin n) : R.Name (fun e => e j) :=
  ⟨_,dt_var j,fun _ _ h => h j⟩

variable {R} {P Q : (Fin n → α) → Prop}

theorem Shown.both (x : R.Shown P) (y : R.Shown Q) :
    R.Shown (fun e => P e ∧ Q e) := by
  obtain ⟨p,d,u⟩ := x
  obtain ⟨q,c,v⟩ := y
  exact ⟨_,dp_and d c,fun σ θ h => and_congr (u σ θ h) (v σ θ h)⟩

theorem Shown.either (x : R.Shown P) (y : R.Shown Q) :
    R.Shown (fun e => P e ∨ Q e) := by
  obtain ⟨p,d,u⟩ := x
  obtain ⟨q,c,v⟩ := y
  exact ⟨_,dp_or d c,fun σ θ h => or_congr (u σ θ h) (v σ θ h)⟩

theorem Shown.implies (x : R.Shown P) (y : R.Shown Q) :
    R.Shown (fun e => P e → Q e) := by
  obtain ⟨p,d,u⟩ := x
  obtain ⟨q,c,v⟩ := y
  exact ⟨_,dp_imp d c,fun σ θ h => imp_congr (u σ θ h) (v σ θ h)⟩

theorem Shown.denies (x : R.Shown P) : R.Shown (fun e => ¬ P e) := by
  obtain ⟨p,d,u⟩ := x
  exact ⟨_,dp_not d,fun σ θ h => not_congr (u σ θ h)⟩

private theorem shift {σ : Fin n → M} {θ : Fin n → α} {d : M} {x : α}
    (h : ∀ i, R.link (σ i) (θ i)) (b : R.link d x) :
    ∀ i, R.link (ext d σ i) (ext x θ i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact b
  · exact h j

variable {F : (Fin n → α) → α → Prop}

theorem Shown.every (H : R.Shown (n := n+1)
    (fun e => F (fun i => e i.succ) (e 0))) : R.Shown (fun e => ∀ x, F e x) := by
  obtain ⟨p,d,u⟩ := H
  refine ⟨fun σ => ∀ b, sat (ext b ρ) a.upper → p (ext b σ),?_,?_⟩
  · apply dp_all
    apply dp_imp (app₁ (upperDef (a := a) (ρ := ρ)) (dt_var 0))
    have same (e : Fin (n+1) → M) : ext (e 0) (fun i : Fin n => e i.succ) = e := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    simpa only [same] using d
  · intro σ θ h
    constructor
    · intro hp x
      obtain ⟨b,bx⟩ := R.onto x
      exact (u _ _ (shift h bx)).mp (hp b ((R.typed b).mpr ⟨x,bx⟩))
    · intro hf b hb
      obtain ⟨x,bx⟩ := (R.typed b).mp hb
      exact (u _ _ (shift h bx)).mpr (hf x)

theorem Shown.some (H : R.Shown (n := n+1)
    (fun e => F (fun i => e i.succ) (e 0))) : R.Shown (fun e => ∃ x, F e x) := by
  obtain ⟨p,d,u⟩ := H
  refine ⟨fun σ => ∃ b, sat (ext b ρ) a.upper ∧ p (ext b σ),?_,?_⟩
  · apply dp_ex
    apply dp_and (app₁ (upperDef (a := a) (ρ := ρ)) (dt_var 0))
    have same (e : Fin (n+1) → M) : ext (e 0) (fun i : Fin n => e i.succ) = e := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    simpa only [same] using d
  · intro σ θ h
    constructor
    · rintro ⟨b,hb,g⟩
      obtain ⟨x,bx⟩ := (R.typed b).mp hb
      exact ⟨x,(u _ _ (shift h bx)).mp g⟩
    · rintro ⟨x,g⟩
      obtain ⟨b,bx⟩ := R.onto x
      exact ⟨b,(R.typed b).mpr ⟨x,bx⟩,(u _ _ (shift h bx)).mpr g⟩

variable {x y z : (Fin n → α) → α}

theorem Detect.applyTo {P : α → α → Prop} (B : R.Detect P)
    (u : R.Name x) (v : R.Name y) : R.Shown (fun e => P (x e) (y e)) := by
  obtain ⟨p,d,h⟩ := B
  obtain ⟨f,i,k⟩ := u
  obtain ⟨g,j,t⟩ := v
  exact ⟨_,app₂ d i j,fun σ θ a => h (k σ θ a) (t σ θ a)⟩

def triple (x y z : α) (j : Nat) := if j = 0 then x else if j = 1 then y else z

theorem quoted (p : Scoped 3) {F : α → α → α → Prop}
    (read : ∀ i j k, B.Fm.Holds r (triple i j k) p.body ↔ F i j k)
    (u : R.Name x) (v : R.Name y) (w : R.Name z) :
    R.Shown (fun e => F (x e) (y e) (z e)) := by
  obtain ⟨f,i,s⟩ := u
  obtain ⟨g,j,t⟩ := v
  obtain ⟨h,k,b⟩ := w
  let eval := fun σ => ext (h σ) (ext (g σ) (ext (f σ) ρ))
  refine ⟨fun σ => sat (eval σ) (Top.part a 3 p),?_,?_⟩
  · apply Cutoff.dp_sat
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · exact k
    refine Fin.cases ?_ (fun l => ?_) l
    · exact j
    refine Fin.cases ?_ (fun l => ?_) l
    · exact i
    · exact dt_const (ρ l)
  · intro σ θ c
    refine Iff.trans (R.part p (eval σ) (triple (x θ) (y θ) (z θ)) rfl ?_) (read ..)
    intro l
    match l with
    | 0 => exact s σ θ c
    | 1 => exact t σ θ c
    | l+2 =>
      have eq : index 3 (l+2) = 0 := by apply Fin.ext; change 3-1-(l+2) = 0; omega
      rw [eq]
      exact b σ θ c

theorem Shown.same (u : R.Name x) (v : R.Name y) :
    R.Shown (fun e => x e = y e) :=
  quoted (B.ArithGraph.eq 0 1) (F := fun i j _ => i = j) (fun _ _ _ => Iff.rfl) u v v

theorem Shown.member (u : R.Name x) (v : R.Name y) :
    R.Shown (fun e => r (x e) (y e)) :=
  quoted (B.ArithGraph.mem 0 1) (F := fun i j _ => r i j) (fun _ _ _ => Iff.rfl) u v v

theorem Shown.pair (u : R.Name x) (v : R.Name y) (w : R.Name z) :
    R.Shown (fun e => Pair r (x e) (y e) (z e)) :=
  quoted (orderedPair 0 1 2) (F := Pair r)
    (fun i j k => holds_pair (m := 3) (s := triple i j k) 0 1 2) u v w

theorem Shown.entry (u : R.Name x) (v : R.Name y) (w : R.Name z) :
    R.Shown (fun e => Entry r (x e) (y e) (z e)) :=
  quoted (B.ArithGraph.entry 0 1 2) (F := Entry r)
    (fun i j k => holds_entry (m := 3) (s := triple i j k) 0 1 2) u v w

theorem Shown.iterate (u : R.Name x) (v : R.Name y) (w : R.Name z) :
    R.Shown (fun e => Step r (x e) (y e) (z e)) :=
  quoted (B.EmbeddingFormula.iterateAt 0 1 2) (F := Step r)
    (fun i j k => holds_step (m := 3) (θ := triple i j k) 0 1 2) u v w

theorem Shown.closed (u : R.Name x) :
    R.Shown (fun e => G.Closed r (x e)) :=
  quoted (B.EmbeddingFormula.transitive 0) (F := fun i _ _ => G.Closed r i)
    (fun i j k => holds_closed (m := 3) (θ := triple i j k) 0) u u u

theorem detectOfShown {P : α → α → Prop}
    (B : R.Shown (n := 2) (fun θ => P (θ 0) (θ 1))) : R.Detect P := by
  obtain ⟨p,d,h⟩ := B
  let tb (x y : α) := ext x (ext y Fin.elim0)
  let tc (x y : M) := ext x (ext y Fin.elim0)
  refine ⟨fun x y => p (tc x y),?_,?_⟩
  · have same (e : Fin 2 → M) : tc (e 0) (e 1) = e := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) i
        rfl
    unfold Definable₂
    simpa only [same] using d
  · intro d b x y dx by'
    apply h (tc d b) (tb x y)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dx
    · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
      exact by'

theorem detectSucc (R : Reading a ρ r) : R.Detect (B.IsSucc r) := by
  apply detectOfShown
  exact quoted (successor 0 1) (F := fun i j _ => B.IsSucc r i j)
    (fun i j k => holds_successor (m := 3) (s := triple i j k) 0 1)
    (Name.slot R 0) (Name.slot R 1) (Name.slot R 1)

theorem unary {P : α → Prop} (chk : R.Shown (n := 1) (fun θ => P (θ 0))) :
    ∃ p : M → Prop, Definable p ∧ ∀ {d i}, R.link d i → (p d ↔ P i) := by
  obtain ⟨p,d,h⟩ := chk
  refine ⟨fun x => p (fun _ => x),?_,fun {b i} hi => h (fun _ => b) (fun _ => i) (fun _ => hi)⟩
  unfold Definable
  have same (σ : Fin 1 → M) : (fun _ : Fin 1 => σ 0) = σ := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  simpa only [same] using d

theorem detectInOmega (R : Reading a ρ r) :
    ∃ p : M → Prop, Definable p ∧ ∀ {d i}, R.link d i → (p d ↔ InOmega r i) := by
  apply unary (P := InOmega r)
  exact quoted (B.ArithGraph.natural 0) (F := fun i _ _ => InOmega r i)
    (fun i j k => holds_natural (m := 3) (s := triple i j k) 0)
    (Name.slot R 0) (Name.slot R 0) (Name.slot R 0)

theorem detectEmpty (R : Reading a ρ r) :
    ∃ p : M → Prop, Definable p ∧ ∀ {d i}, R.link d i → (p d ↔ ∀ x, ¬ r x i) := by
  apply unary (P := fun i => ∀ x, ¬ r x i)
  apply Shown.every
  exact Shown.denies (Shown.member (Name.slot R 0) (Name.slot R 1))

private theorem through_iff (i l f : α) :
    Through r i l f ↔
    (∀ p, r p f → ∃ k b, (r k i ∨ k = i) ∧ Pair r p k b) ∧
    (∀ k, (r k i ∨ k = i) → ∃ b, Entry r f k b ∧ ∀ v, Entry r f k v → b = v) ∧
    ∀ k b, Entry r f k b → r b l :=
  ⟨fun h => ⟨h.pairs,h.total,h.range⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem detectThrough (R : Reading a ρ r) (l : α) :
    R.Detect (fun i f => Through r i l f) := by
  apply detectOfShown
  simp only [through_iff]
  repeat' first
    | apply Name.slot
    | apply Name.parameter
    | apply Shown.pair
    | apply Shown.entry
    | apply Shown.member
    | apply Shown.same
    | apply Shown.both
    | apply Shown.either
    | apply Shown.implies
    | apply Shown.every
    | apply Shown.some

theorem goodDef {band : α → α → Prop} (B : R.Detect band) (K l e u : α) :
    ∃ p : M → Prop, Definable p ∧
      ∀ {d i}, R.link d i → (p d ↔ Good r K l e u band i) := by
  have t := R.detectThrough l
  have chk : R.Shown (n := 1) (fun θ => Good r K l e u band (θ 0)) := by
    unfold Good
    repeat' first
      | apply Name.slot
      | apply Name.parameter
      | apply Shown.closed
      | apply Shown.iterate
      | apply Shown.entry
      | apply t.applyTo
      | apply B.applyTo
      | apply Shown.member
      | apply Shown.denies
      | apply Shown.both
      | apply Shown.implies
      | apply Shown.every
      | apply Shown.some
  exact unary (P := Good r K l e u band) chk

#print axioms goodDef
end LTF.TOP3.Reading

import LTF.G.TwoLevels
import LTF.G.Representation

namespace LTF.G
variable {α σ : Type}

/-- F supplies the auxiliary structure and its shift. Parameters include
a formula tag, fixed by the shift. read is the output of a qualified
record at the fixed first input. The two atomic laws state how that
output reads at the second input and how positive rows are interpreted. -/
structure Arena (α σ : Type) where
  edge : α → α → Prop
  cut : Nat → α → Prop
  test : σ → α → Prop
  h : α → α
  j : σ → σ
  nextCut : ∀ n x, cut n x → cut (n+1) x
  down : ∀ n x y, cut n y → edge x y → cut n x
  fixed : ∀ x, cut 0 x → h x = x
  shift : ∀ {m : Nat} (f : TwoLevels.Aux m) (n : Nat) (p : σ) (v : Fin m → α),
    TwoLevels.holds edge cut test n p v f ↔
      TwoLevels.holds edge cut test (n+1) (j p) (h ∘ v) f
  truth : ∃ p, ∀ x, test p x
  restrict : ∀ a p, ∃ q, ∀ x, test q x ↔ edge x a ∧ test p x
  read : α → α → Prop
  output : Nat → σ → α
  eligible : ∀ n p, cut (n+1) (output n p)
  positive : ∀ n p x, edge x (output n p) ↔ read (output n p) x
  inRange : ∀ n p x, cut n x → (read (output n p) x ↔ test p x)
  outside : ∀ n p x, ¬ cut n x → ¬ read (output n p) x

namespace Arena
variable (B : Arena α σ)

abbrev Tag (n : Nat) := {x // B.cut n x}
def rel (n : Nat) (x y : B.Tag n) := B.edge x.val y.val
def up (n : Nat) (x : B.Tag n) : B.Tag (n+1) :=
  ⟨x.val,B.nextCut n x.val x.property⟩

theorem initial (n : Nat) : Initial (B.rel n) (B.rel (n+1)) (B.up n) := by
  refine ⟨?_,fun _ _ => Iff.rfl,?_⟩
  · intro x y e
    have hv : (B.up n x).val = (B.up n y).val :=
      congrArg (fun z : B.Tag (n+1) => z.val) e
    exact Subtype.ext hv
  · intro y z e
    exact ⟨⟨z.val,B.down n z.val y.val y.property e⟩,Subtype.ext rfl⟩

theorem output_iff (n : Nat) (p : σ) (x : α) :
    B.edge x (B.output n p) ↔ B.cut n x ∧ B.test p x := by
  rw [B.positive]
  constructor
  · intro e
    have d : B.cut n x := Classical.byContradiction (fun h => B.outside n p x h e)
    exact ⟨d,(B.inRange n p x d).mp e⟩
  · rintro ⟨d,e⟩
    exact (B.inRange n p x d).mpr e

theorem source : TwoLevels.Source B.edge B.cut B.test B.h B.j := by
  refine ⟨B.fixed,fun a x => B.down 0 x a,?_,B.shift⟩
  intro a p
  obtain ⟨q,hq⟩ := B.restrict a p
  exact ⟨B.output 0 q,B.eligible 0 q,fun x =>
    (B.output_iff 0 q x).trans (and_congr Iff.rfl (hq x))⟩

theorem unit (n : Nat) : Row (B.rel (n+1)) (fun v => ∃ x, B.up n x = v) := by
  obtain ⟨p,hp⟩ := B.truth
  refine ⟨⟨B.output n p,B.eligible n p⟩,fun v => (B.output_iff n p v.val).trans ?_⟩
  constructor
  · rintro ⟨d,_⟩
    exact ⟨⟨v.val,d⟩,Subtype.ext rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.property,hp _⟩

/-- The test may refer to parameters outside cut n. -/
def Named (n : Nat) (P : B.Tag n → Prop) :=
  ∃ p, ∀ x : B.Tag n, B.test p x.val ↔ P x

theorem slice {n : Nat} {P : B.Tag n → Prop} (d : B.Named n P) :
    Slice (B.rel n) P := by
  obtain ⟨p,hp⟩ := d
  intro a
  obtain ⟨b,hb,e⟩ := TwoLevels.subrow B.source n p a.val a.property
  exact ⟨⟨b,hb⟩,fun v => (e v.val).trans (and_congr Iff.rfl (hp v))⟩

/-- Only formula expressibility is required here, with no output labels. -/
structure Tests (n : Nat) : Prop where
  good : B.Named (n+1) (W (B.rel (n+1)))
  point : ∀ q, B.Named n (fun x => B.rel (n+1) (B.up n x) q)
  scan : ∀ q t, B.Named n (Scan (B.rel n) (Trim (B.rel n) t
    (fun x y => Reads (B.rel (n+1)) q (B.up n x) (B.up n y))))

def ops (n : Nat) (T : B.Tests n) :
    RecordOps (B.rel n) (B.rel (n+1)) (B.up n) where
  initial := B.initial n
  unit := B.unit n
  test := B.slice T.good
  point q := B.slice (T.point q)
  scan q t := B.slice (T.scan q t)

/-- The conclusion specifies a label, not just a class. -/
theorem representation (n : Nat) (L : Level (B.rel n)) (M : Level (B.rel (n+1)))
    (T : B.Tests n) :
    ∃ t, ∃ ht : W (B.rel (n+1)) t,
      (∀ v, B.rel (n+1) v t ↔ (∃ x, B.up n x = v) ∧ W (B.rel (n+1)) v) ∧
      (∀ Z, M.mem Z (M.cls t ht) ↔ ∃ X, ((B.ops n T).adj L M).inc X = Z) ∧
      Closed M.mem (M.cls t ht) ∧
      (∀ u (hu : W (B.rel (n+1)) u), Sim (B.rel (n+1)) t u →
        ∀ v (hv : W (B.rel (n+1)) v), M.mem (M.cls v hv) (M.cls u hu) ↔
          ∃ x, W (B.rel n) x ∧ Sim (B.rel (n+1)) (B.up n x) v) :=
  represent L M (B.ops n T)

#check representation
#print axioms source
#print axioms slice
#print axioms representation
end Arena
end LTF.G

import LTF.TOP3.SyntaxRateStep
import LTF.TOP3.SyntaxValid

/-! Charge a formula profile on its first occurrence. A later checked
segment with the same profile uses its predecessor's actual judgement.
The counter is bounded by the internal range of record codes. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open Wire (checkedLow segmentLe Occurs)
variable {M : Type} [Ops M] [IsPA M]
  {d t q p i j a u v x o b n k m : M} {C : M → M → Prop}

def Reuse (m d : M) (C : M → M → Prop) :=
  ∀ {n u a t q i}, Segment d u → Checked u a → Segment d t → Checked t q →
    Records m a i → Records m q i → C n a → C n q

def Priced (m d : M) (C : M → M → Prop) (o k t : M) :=
  Segment d t → ∀ q, Checked t q → C (payment o k (score m d t)) q

private theorem priceDef (r : Rates d C k) (m o : M) :
    Definable (Priced m d C o k) := by
  let Z := fun t => Segment d t → ∀ q, Checked t q → ∀ i, score m d t = i →
    C (payment o k i) q
  have same : Priced m d C o k = Z := by
    funext t
    apply propext
    exact ⟨by rintro h a q b i rfl; exact h a q b,fun h a q b => h a q b _ rfl⟩
  rw [same]
  have f := Wire.segmentDef d
  have g := Wire.checkedDef (M := M)
  have p := scoreDef m d
  have z := r.expressed
  unfold Definable Z payment
  repeat' first
    | apply app₁ f
    | apply app₂ g
    | apply app₂ p
    | apply app₂ z
    | apply dp_imp
    | apply dp_all
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem charge (r : Rates d C k) (f : Origins d C o) (reuse : Reuse m d C)
    (t : M) : Priced m d C o k t := by
  apply strong_induction_on t (priceDef r m o)
  intro x prior hit q ok
  obtain ⟨i,c⟩ := records m q
  rcases firstOrSeen hit ok c with ⟨u,a,h,g,b,w⟩|fresh
  · exact r.weaken (reuse g b hit ok w c (prior u h g a b))
      (paymentMono o k (scoreMono m d (le_of_lt h)))
  have low := lt_of_le_of_lt (zero_le _) (fresh q (checkedLow ok))
  obtain ⟨j,e⟩ := pos_is_succ low
  rw [e,paymentNext]
  refine r.step f (le_add_right ..) ?_ hit ok
  intro u h g a b
  have l := fresh u h
  rw [e] at l
  exact r.weaken (prior u h g a b) (paymentMono o k (lt_succ.mp l))

theorem compressed (r : Rates d C k) (f : Origins d C o) (reuse : Reuse m d C)
    (hit : Segment d t) (ok : Checked t q) : C (payment o k (count m)) q :=
  r.weaken (charge r f reuse t hit q ok) (paymentMono o k (scoreCeiling ..))

open LTF.E.Coded.PAQuery (Table)
open Env (slots edit)
variable {s T₀ h H l X B : M} {T : Table s T₀} {P : Slots T h M}
  {p₀ : Env.Finite P B} {c : Chain T h H l X} {raw : M → M → M → Prop}

theorem onTable (g : Command.Good c.series (edit p₀ d) (Env.Binary.table c.series P raw d B) v d)
    (hd : lt d H)
    (f : Logic d (Test.top (Point.frame c.series (slots p₀ d)))
      (tests c.series (slots p₀ d) v hd) (edit p₀ d).under)
    (leaf : Origins d (Command.Valid (Test.top (Point.frame c.series (slots p₀ d)))
      (tests c.series (slots p₀ d) v hd)) o)
    (ok : Checked d q) :
    Command.Valid (Test.top (Point.frame c.series (slots p₀ d)))
      (tests c.series (slots p₀ d) v hd)
      (payment o (num 2) (count (add (peak d) (peak d)))) q := by
  have reuse : Reuse (add (peak d) (peak d)) d
      (Command.Valid (Test.top (Point.frame c.series (slots p₀ d)))
        (tests c.series (slots p₀ d) v hd)) := by
    intro n u a t q i h l z b y e paid w x step bad
    exact Env.Binary.reuse g hd h l z b y e paid step bad
  intro w x step bad
  exact compressed (rates f) leaf reuse (Segment.suffix (drops_start _)) ok step bad

#print axioms compressed
#print axioms onTable
end LTF.TOP3.Command.Syntax

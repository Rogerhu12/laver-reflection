import LTF.G.Predicates
import LTF.G.Raw

namespace LTF.G
variable {α β Γ : Type} {r : α → α → Prop} {s : β → β → Prop} {i : α → β}

namespace Pure

theorem matching {q x y : Γ → β} (hq : Var i q) (hx : Var i x) (hy : Var i y) :
    Pure s i (fun z => MatchRow s (Reads s (q z)) (x z) (y z)) := by
  unfold MatchRow
  apply Pure.both
  · apply Pure.all
    apply Pure.imp
    · exact .mem .top (.wk hx)
    apply Pure.ex
    exact .both (.mem .top (.wk (.wk hy))) (reads (.wk (.wk hq)) (.wk .top) .top)
  · apply Pure.all
    apply Pure.imp
    · exact .mem .top (.wk hy)
    apply Pure.ex
    exact .both (.mem .top (.wk (.wk hx))) (reads (.wk (.wk hq)) .top (.wk .top))

theorem bis {q : Γ → β} (hq : Var i q) :
    Pure s i (fun z => Bis s (Reads s (q z))) := by
  unfold Bis
  apply Pure.all
  apply Pure.all
  exact .imp (reads (.wk (.wk hq)) (.wk .top) .top)
    (matching (.wk (.wk hq)) (.wk .top) .top)

theorem sim {x y : Γ → β} (hx : Var i x) (hy : Var i y) :
    Pure s i (fun z => Sim s (x z) (y z)) := by
  unfold Sim
  apply Pure.ex
  exact .both (bis .top) (reads .top (.wk hx) (.wk hy))

theorem trimmed (s : β → β → Prop) (t : β) (R : β → β → Prop)
    (d : Pure s id (fun z : β × (β × β) => R z.2.1 z.1)) :
    Pure s id (fun p => Scan s (Trim s t R) p) := by
  unfold Scan Trim
  apply Pure.ex
  apply Pure.ex
  exact .both
    (.both (.mem (.wk .top) (.param t)) (.both (.mem .top (.param t)) d))
    (op (.wk .top) .top (.wk (.wk .root)))

end Pure

theorem Comprehension.cuts (C : Comprehension s) : Cuts s := by
  constructor
  · intro t
    exact C _ (Pure.trimmed s t Eq (.eq (.wk .top) .top))
  · intro t
    exact C _ (Pure.trimmed s t (fun x y => Sim s y x) (Pure.sim .top (.wk .top)))
  · intro t
    apply C
    apply Pure.trimmed
    unfold Chain
    apply Pure.ex
    exact .both (Pure.sim (.wk (.wk .top)) .top) (Pure.sim .top (.wk .top))
  · intro t x y
    apply C
    apply Pure.trimmed
    unfold Extra
    exact .either (Pure.sim (.wk .top) .top)
      (.both (.eq (.wk .top) (.param x)) (.eq .top (.param y)))

namespace Arena
variable {σ : Type} (B : Arena α σ)

/-- Existential and fixed-formula instances of adjacent elementarity
on raw cuts. No bound or closure assertion is assumed. -/
structure Reflects (n : Nat) : Prop where
  two : ∀ x y, (∃ p, Double (B.rel n) x y p) ↔
    ∃ p, Double (B.rel (n+1)) (B.up n x) (B.up n y) p
  join : ∀ x y, Row (B.rel n) (fun z => B.rel n z x ∨ B.rel n z y) ↔
    Row (B.rel (n+1)) (fun z => B.rel (n+1) z (B.up n x) ∨ B.rel (n+1) z (B.up n y))
  cover : ∀ x, Encloses (B.rel n) x ↔ Encloses (B.rel (n+1)) (B.up n x)
  box : ∀ x, PairBound (B.rel n) x ↔ PairBound (B.rel (n+1)) (B.up n x)

theorem comprehension (n : Nat) (d : B.Readable n) : Comprehension (B.rel (n+1)) :=
  fun P p => B.slice (d P p).1

theorem rawOps (n : Nat) (d : B.Readable n) (e : B.Reflects n) :
    Raw (B.rel n) (B.rel (n+1)) (B.up n) := by
  have D := B.initial n
  have C := B.comprehension n d
  refine ⟨D.down,B.unit n,?_,?_,e.two,e.join,e.cover,?_,e.box⟩
  · intro x y
    exact C _ (.either (.eq .root (.param (B.up n x))) (.eq .root (.param (B.up n y))))
  · intro x y
    exact C _ (.either (.mem .root (.param (B.up n x))) (.mem .root (.param (B.up n y))))
  · intro x y p
    refine ⟨D.pair_up,?_⟩
    intro h
    obtain ⟨a,b,u,v,o⟩ := D.pair_down h
    have ex := D.inject a x u
    have ey := D.inject b y v
    subst a
    subst b
    exact o

/-- Pure tests on each cut, and on the next cut with a lower input. -/
structure Language : Prop where
  same : ∀ n, ∀ P : B.Tag n → Prop, Pure (B.rel n) id P → B.Named n P
  higher : ∀ n, B.Readable n
  elementary : ∀ n, B.Reflects n

def level (D : B.Language) (n : Nat) : Level (B.rel n) :=
  let c : Comprehension (B.rel n) := fun P p => B.slice (D.same n P p)
  { toRows := (B.rawOps n (D.higher n) (D.elementary n)).rows
    toCuts := c.cuts }

def adjacent (D : B.Language) (n : Nat) :
    Adj (B.level D n) (B.level D (n+1)) (B.up n) :=
  (B.ops n (B.tests n (D.higher n))).adj (B.level D n) (B.level D (n+1))

theorem representLevel (D : B.Language) (n : Nat) :
    let L := B.level D n
    let M := B.level D (n+1)
    ∃ t, ∃ ht : W (B.rel (n+1)) t,
      (∀ v, B.rel (n+1) v t ↔ (∃ x, B.up n x = v) ∧ W (B.rel (n+1)) v) ∧
      (∀ Z, M.mem Z (M.cls t ht) ↔ ∃ X : L.World, (B.adjacent D n).inc X = Z) ∧
      Closed M.mem (M.cls t ht) ∧
      (∀ u (hu : W (B.rel (n+1)) u), Sim (B.rel (n+1)) t u →
        ∀ v (hv : W (B.rel (n+1)) v), M.mem (M.cls v hv) (M.cls u hu) ↔
          ∃ x, W (B.rel n) x ∧ Sim (B.rel (n+1)) (B.up n x) v) :=
  B.representReadable n (B.level D n) (B.level D (n+1)) (D.higher n)

#check representLevel
#print axioms representLevel
#print axioms level
end Arena
end LTF.G

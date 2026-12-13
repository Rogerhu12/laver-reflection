import LTF.E.History

/-! Connecting finite observations to selected names. Each trial has a
single old history for the selected name. Query times may vary. -/
namespace LTF.E.Transfer

variable {R V : Type} {good : R → Prop} {edges : R → Nat} {holds : R → Nat → Prop}
    {t : Tags V} {pick : Nat → Prop} {h : V → V} {z : V} {A B : V → Prop}

/-- These are interpretation rules for the individual tags. None requires
a reading to agree with a formula sign. The history extractor takes only
the trial as input. In particular changing either name cannot change it. -/
structure Presentation (good : R → Prop) (edges : R → Nat) (holds : R → Nat → Prop)
    (t : Tags V) (h : V → V) (z : V) (A B : V → Prop) where
  cost : V → V → Nat
  history : R → Option History
  locate : R → (w : History) → V → V → Option w.Query
  ready : ∀ a x y i j, good a → cost x y + 1 ≤ edges a →
    holds a (t.history z) → holds a (t.link x (h x)) →
    holds a (t.read z x y i) → holds a (t.body (h x) y j) →
    ∃ w, history a = some w ∧ ∃ q, locate a w x y = some q
  bounds : ∀ {a w x y q}, history a = some w → locate a w x y = some q →
    (A x ∧ B y ↔ w.inside q.x q.y)
  read : ∀ {a w x y q i}, history a = some w → locate a w x y = some q →
    holds a (t.read z x y i) →
    if i then w.member w.record q.k q.x q.y else w.negative w.record q.k q.x q.y
  body : ∀ {a w x y q j}, history a = some w → locate a w x y = some q →
    holds a (t.link x (h x)) → holds a (t.body (h x) y j) → w.inside q.x q.y →
    (if j then w.A.pos else w.A.neg) (w.args q.k q.x q.y) (w.T (q.k+1))

namespace Presentation
variable (p : Presentation good edges holds t h z A B)

def inspect (a : R) (x y : V) :=
  (p.history a).bind fun w => (p.locate a w x y).map History.Query.inspect

theorem locateOf {a : R} {x y : V} {i : Inspection} (e : p.inspect a x y = some i) :
    ∃ w, p.history a = some w ∧ ∃ q, p.locate a w x y = some q ∧ q.inspect = i := by
  unfold inspect at e
  cases hw : p.history a with
  | none => rw [hw] at e; cases e
  | some w =>
    simp only [hw,Option.bind_some] at e
    cases hq : p.locate a w x y with
    | none => rw [hq] at e; cases e
    | some q =>
      rw [hq] at e
      exact ⟨w,rfl,q,hq,Option.some.inj e⟩

def decode : Decode good edges holds t h z A B where
  cost := p.cost
  atQuery := p.inspect
  ready := by
    intro a x y i j ok le hz link rd bd
    obtain ⟨w,hw,q,hq⟩ := p.ready a x y i j ok le hz link rd bd
    exact ⟨q.inspect,by simp only [inspect,hw,Option.bind_some,hq,Option.map_some]⟩
  bounds := by
    intro a x y i e
    obtain ⟨w,hw,q,hq,rfl⟩ := p.locateOf e
    exact (p.bounds hw hq).trans q.inside_iff.symm
  read := by
    intro a x y i b e read
    obtain ⟨w,hw,q,hq,rfl⟩ := p.locateOf e
    exact q.response (p.read hw hq read)
  formula := by
    intro a x y i b e link body inside
    obtain ⟨w,hw,q,hq,rfl⟩ := p.locateOf e
    have f := p.body hw hq link body (q.inside_iff.mp inside)
    cases b <;> exact f

end Presentation

/-- A single relation code serves every predicate and the equality
instance. The signed decisions are those of the chosen diagram. -/
theorem graphOfTrials {C : V → Prop} {rel : V → V → V → Prop}
    (common : Common pick (live good edges holds))
    (old : ∃ z, C z ∧ Chosen t pick h z ∧ Nonempty (Presentation good edges holds t h z A B))
    (rd : ∀ z x y, pick (t.read z x y true) ↔ rel z x y)
    (eq : ∀ u y, pick (t.body u y true) ↔ y = u) :
    ∃ z, C z ∧ ∀ x y, rel z x y ↔ A x ∧ B y ∧ y = h x := by
  obtain ⟨z,cz,chosen,⟨p⟩⟩ := old
  exact graph common ⟨z,cz,chosen,p.decode.realize⟩ rd eq

/-- A fixed dummy first argument gives the output, in-range and outside
fields used by adjacent-level comprehension. -/
theorem outputs {S : Type} {cut : Nat → V → Prop} {test : S → V → Prop}
    {rel : V → V → V → Prop} {tag : Nat → S → Tags V} {x₀ : V}
    (common : Common pick (live good edges holds))
    (old : ∀ n p, ∃ z, cut (n+1) z ∧ Chosen (tag n p) pick h z ∧
      Nonempty (Presentation good edges holds (tag n p) h z A (cut n)))
    (zero : A x₀)
    (rd : ∀ n p z x y, pick ((tag n p).read z x y true) ↔ rel z x y)
    (bd : ∀ n p u y, pick ((tag n p).body u y true) ↔ test p y) :
    ∃ out : Nat → S → V, (∀ n p, cut (n+1) (out n p)) ∧
      (∀ n p y, cut n y → (rel (out n p) x₀ y ↔ test p y)) ∧
      (∀ n p y, ¬ cut n y → ¬ rel (out n p) x₀ y) := by
  have existsRow (n : Nat) (p : S) : ∃ z, cut (n+1) z ∧
      ∀ y, rel z x₀ y ↔ cut n y ∧ test p y := by
    obtain ⟨z,hz,c,⟨q⟩⟩ := old n p
    refine ⟨z,hz,fun y => ?_⟩
    rw [← rd n p,compare c common q.decode.realize,bd,and_iff_right zero]
  let out n p := Classical.choose (existsRow n p)
  have key n p := Classical.choose_spec (existsRow n p)
  exact ⟨out,fun n p => (key n p).1,
    fun n p y hy => ((key n p).2 y).trans (and_iff_right hy),
    fun n p y hy hit => hy (((key n p).2 y).mp hit).1⟩

end LTF.E.Transfer

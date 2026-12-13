import LTF.I.Translate

/-! Track a set of names which cannot occur free. At depth d the
arithmetic environment uses 3 through d+2. Template names below 3
are hidden by explicit binders. Term graphs have one extra output. -/
namespace LTF.I.Translate
open Laver.Arith Program B.Internal

def Avoids (q : Nat) (P : Nat → Prop) : Prop :=
  ∃ f : B.Fm, q = f.code ∧ ∀ v, P v → f.free v = false

def outside (d v : Nat) : Prop := v < 3 ∨ d + 3 ≤ v
def except (P : Nat → Prop) (x v : Nat) := P v ∧ v ≠ x

abbrev Builds (ρ : Env 10) (t : T) (P : Nat → Prop) : Prop :=
  Avoids (t.eval ρ) P

namespace Avoids
variable {P Q : Nat → Prop} {q : Nat} {ρ : Env 10} {p r x y z : T}

theorem restrict (h : Avoids q P) (he : ∀ v, Q v → P v) : Avoids q Q := by
  obtain ⟨a,e,f⟩ := h
  exact ⟨a,e,fun v hv => f v (he v hv)⟩

theorem eq (hx : ∀ v, P v → v ≠ x.eval ρ) (hy : ∀ v, P v → v ≠ y.eval ρ) :
    Builds ρ (eqF x y) P := by
  refine ⟨.eq (x.eval ρ) (y.eval ρ), rfl, ?_⟩
  intro v hv
  simp [B.Fm.free, hx v hv, hy v hv]

theorem mem (hx : ∀ v, P v → v ≠ x.eval ρ) (hy : ∀ v, P v → v ≠ y.eval ρ) :
    Builds ρ (memF x y) P := by
  refine ⟨.mem (x.eval ρ) (y.eval ρ), rfl, ?_⟩
  intro v hv
  simp [B.Fm.free, hx v hv, hy v hv]

theorem neg (a : Builds ρ p P) : Builds ρ (negF p) P := by
  obtain ⟨f,hf,h⟩ := a
  exact ⟨.neg f, by simp only [negF, eval_nodeT, List.map_cons, List.map_nil, hf, B.Fm.code], h⟩

theorem imp (a : Builds ρ p P) (b : Builds ρ r P) : Builds ρ (impF p r) P := by
  obtain ⟨f,hf,h⟩ := a
  obtain ⟨g,hg,k⟩ := b
  refine ⟨.imp f g, by simp only [impF, eval_nodeT, List.map_cons, List.map_nil, hf, hg,
    B.Fm.code], ?_⟩
  intro v hv
  simp only [B.Fm.free, h v hv, k v hv, Bool.false_or]

theorem conj (a : Builds ρ p P) (b : Builds ρ r P) : Builds ρ (andF p r) P :=
  neg (imp a (neg b))

theorem all (a : Builds ρ p (except P (x.eval ρ))) :
    Builds ρ (allF x p) P := by
  obtain ⟨f,hf,h⟩ := a
  refine ⟨.all (x.eval ρ) f, by simp only [allF, eval_nodeT, List.map_cons, List.map_nil,
    hf, B.Fm.code], ?_⟩
  intro v hv
  by_cases e : v = x.eval ρ
  · simp [B.Fm.free,e]
  · simp [B.Fm.free,h v ⟨hv,e⟩]

theorem ex (a : Builds ρ p (except P (x.eval ρ))) : Builds ρ (exF x p) P :=
  neg (all (neg a))

theorem hide {i : Nat} (hx : ∀ v, P v → v ≠ x.eval ρ)
    (a : Builds ρ p (except P i)) : Builds ρ (localize i x p) P :=
  ex (conj (eq (fun _ h => h.2) (fun v h => hx v h.1)) a)

theorem literal (f : B.Fm) (h : ∀ v, P v → f.free v = false) :
    Builds ρ (.num f.code) P := ⟨f,rfl,h⟩

theorem zero (hx : ∀ v, P v → v ≠ x.eval ρ) :
    Builds ρ (localize 0 x (.num (B.nm 0 0).code)) P :=
  hide hx (literal (B.nm 0 0) fun v h => B.nm_free 0 0 v h.2)

theorem nat (hx : ∀ v, P v → v ≠ x.eval ρ) : Builds ρ (natAt x) P := by
  apply hide hx
  let a := B.ArithGraph.natural (m := 1) 0
  exact literal a.body fun v h => a.bounded v (Nat.pos_of_ne_zero h.2)

theorem succ (hx : ∀ v, P v → v ≠ x.eval ρ) (hy : ∀ v, P v → v ≠ y.eval ρ) :
    Builds ρ (succAt x y) P := by
  apply hide hx
  apply hide (fun v h => hy v h.1)
  exact literal (B.succAt 0 1) fun _ h => B.succAt_free h.1.2 h.2

theorem op (f : B.ArithGraph.Ternary) (hx : ∀ v, P v → v ≠ x.eval ρ)
    (hy : ∀ v, P v → v ≠ y.eval ρ) (hz : ∀ v, P v → v ≠ z.eval ρ) :
    Builds ρ (localize 0 x (localize 1 y (localize 2 z
      (.num (f (j := 3) 0 1 2).body.code)))) P := by
  apply hide hx
  apply hide (fun v h => hy v h.1)
  apply hide (fun v h => hz v h.1.1)
  refine literal (f (j := 3) 0 1 2).body ?_
  rintro v ⟨⟨⟨_,h⟩,k⟩,l⟩
  exact (f (j := 3) 0 1 2).bounded v (by omega)

end Avoids
end LTF.I.Translate

import LTF.HUGE.Seed.Cardinality

/-! The chosen order isomorphism belongs to the level: its range is a subset of the upper ordinal and both coordinates of its graph are bounded. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def Increasing (r : X → X → Prop) (f k : X) :=
  ∀ i, r i k → ∀ j, r j k → ∀ u, Reads r f i u → ∀ v, Reads r f j v → (r i j ↔ r u v)

def TraceIn (r : X → X → Prop) (V x b k : X) :=
  ∃ t, r t V ∧ ∃ f, r f V ∧ (∀ z, r z t ↔ r z x ∧ r z b) ∧
    Bijection r f k t ∧ Increasing r f k

theorem trace_iff (D : Boundary r V) (hb : r b V) (hk : r a V) :
    TraceIn r V x b a ↔ TraceType r x b a := by
  constructor
  · rintro ⟨t,_,f,_,p,g,h⟩
    exact ⟨t,f,p,g,fun i m j n u v l => h i m j n u l.1 v l.2⟩
  rintro ⟨t,f,p,g,h⟩
  have mt := D.subset (b := t) hb (fun z m => ((p z).mp m).2)
  exact ⟨t,mt,f,D.graph hk mt g.1.1,p,g,fun i m j n u l v k => h i m j n u v ⟨l,k⟩⟩

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

private theorem value_iff {f : X} {R : X → Prop} :
    (¬ ∃ t, Reads r f a t ∧ ¬ R t) ↔ (∀ t, Reads r f a t → R t) :=
  ⟨fun g t m => Classical.byContradiction (fun u => g ⟨t,m,u⟩),
    fun g ⟨t,m,u⟩ => u (g t m)⟩

theorem allValue {F H : Γ → X → Prop} (a : Name A h k) (b : Name A l m)
    (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∀ x, Reads r (h t) (l t) x → F t x)
      (fun t => ∀ y, Reads r (k t) (m t) y → H t y) :=
  (value (F := fun t x => ¬ F t x) (H := fun t y => ¬ H t y) a b d.neg).neg.congr
    (fun _ => value_iff) (fun _ => value_iff)

theorem increasing (f : Name A h k) (b : Name A l m) :
    Parallel A (fun t => Increasing r (h t) (l t)) (fun t => Increasing r (k t) (m t)) := by
  unfold Increasing
  apply onSet b
  apply onSet b.wk
  apply allValue f.wk.wk Name.top.wk
  apply allValue f.wk.wk.wk Name.top.wk
  exact .iff (.mem Name.top.wk.wk.wk Name.top.wk.wk) (.mem Name.top.wk .top)

theorem traceType (a : Name A h k) (b : Name A l m) (c : Name A p q) :
    Parallel A (fun t => TraceType r (h t) (l t) (p t))
      (fun t => TraceType r (k t) (m t) (q t)) := by
  have u : Parallel A (fun t => TraceIn r V (h t) (l t) (p t))
      (fun t => TraceIn r W (k t) (m t) (q t)) := by
    unfold TraceIn
    apply ex
    apply ex
    apply both
    · apply cut Name.top.wk a.wk.wk
      exact .mem .top b.wk.wk.wk
    exact .both (.bijection .top c.wk.wk Name.top.wk) (.increasing .top c.wk.wk)
  exact u.adjust (fun _ m => trace_iff E.src (b.low m) (c.low m))
    (fun _ m => trace_iff E.tgt (b.high m) (c.high m))

#print axioms traceType
end Parallel

end LTF.HUGE.Standard.Seed

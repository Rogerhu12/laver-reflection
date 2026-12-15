import LTF.DESCENT.Adapter
import LTF.TOP3.Check

/-! Reconstruct all required critical sequences from a single action
on a definable family of bands. No history, graph of a critical
sequence, or validity of an E instance is an input. -/
namespace LTF.DESCENT.World.NumberOps
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.TOP3.Critical
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} (k : w.NumberOps)

theorem traceDef {P : X → Prop} (d : Definable (fun u => P (w.read u))) :
    Definable (fun i => P (k.number i)) := by
  have eq (i : M) : P (k.number i) ↔ ∃ u, w.Digit i u ∧ P (w.read u) := by
    constructor
    · obtain ⟨u,h⟩ := k.total i
      rw [k.value h]
      exact fun p => ⟨u,h,p⟩
    rintro ⟨u,h,p⟩
    rw [k.value h]
    exact p
  simp only [Definable,eq]
  apply dp_ex
  apply dp_and
  · apply app₂ w.digitDef <;> apply dt_var
  apply app₁ d (dt_var _)

theorem monotone {m n : M} (small : le m n) :
    G.Sub w.mem (k.number m) (k.number n) := by
  rcases small with h | rfl
  · obtain ⟨t,e⟩ := lt_iff_add.mp h
    intro x hx
    have dx : Definable (fun i => w.mem x (k.number i)) := by
      apply k.traceDef
      have d : Definable (fun a => w.mem (w.read (w.quote x)) (w.read a)) :=
        app₂ w.memDef (dt_const _) (dt_var _)
      rwa [w.read_quote] at d
    let P := fun j => w.mem x (k.number (add m j))
    have dp : Definable P := by
      unfold P Definable
      apply app₁ dx (dt_add (dt_const m) (dt_var _))
    have start : P (num 0) := by
      unfold P
      rwa [add_zero]
    have step : ∀ j, P j → P (S j) := by
      intro j prev
      unfold P
      rw [add_succ]
      exact (k.increase _ _).mpr (.inl prev)
    rw [e]
    exact induction_on (P := P) (S t) dp start step
  exact fun _ h => h

theorem chain (m : M) {l e a : X} {band : X → X → Prop}
    (put : Adjoin w.mem) (first : First w.mem l e a)
    (d : Definable₂ (fun i v => band (w.read i) (w.read v)))
    (init : band (k.number (num 0)) a)
    (step : Advance w.mem (k.number m) l e band) :
    Sem w.mem (k.number m) l e := by
  obtain ⟨b,ρ,R,matchAt⟩ := w.presentation
  have detect : R.Detect band := by
    refine ⟨_,d,?_⟩
    intro i j x y hx hy
    rw [(matchAt _ _).mp hx,(matchAt _ _).mp hy]
  let P := Good w.mem (k.number m) l e a band
  have dp : Definable (fun i => P (k.number i)) := by
    apply k.traceDef
    obtain ⟨p,hp,test⟩ := TOP3.Reading.goodDef detect (k.number m) l e a
    have heq : p = fun v => P (w.read v) :=
      funext fun v => propext (test ((matchAt v _).mpr rfl))
    rwa [heq] at hp
  have ok : P (k.number m) := induction_on m dp (base put first.1 k.first init)
    (fun j h => promote put step h (k.increase j))
  obtain ⟨D,g,z,h⟩ := finish put first ok
  exact ⟨D,g,z,a,h⟩

end LTF.DESCENT.World.NumberOps

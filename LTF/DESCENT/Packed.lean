import LTF.DESCENT.Value

/-! Expose a definable relation through two input slots and a
single parameter. This is used to apply the existing TOP3 arithmetic
induction on representatives with an arbitrary finite parameter list. -/
namespace LTF.DESCENT.Packed
open Laver.Arith LTF.A.Model LTF.B.HeadCheck
variable {M : Type} [Ops M] [IsPA M] {k : Nat} {P : M → M → Prop}

def swap : Sub (k+4) (k+4) :=
  Fin.cases (.var 2) (Fin.cases (.var 3)
    (Fin.cases (.var 0) (Fin.cases (.var 1) (fun i => .var i.succ.succ.succ.succ))))

omit [IsPA M] in
theorem swapped (ρ : Fin k → M) (a b x y : M) (p : Form (k+4)) :
    sat (ext a (ext b (ext x (ext y ρ)))) (p.sub swap) ↔
    sat (ext x (ext y (ext a (ext b ρ)))) p := by
  rw [sat_sub]
  have h : (fun i => val (ext a (ext b (ext x (ext y ρ)))) (swap i)) =
      ext x (ext y (ext a (ext b ρ))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun u => ?_) j
    · rfl
    refine Fin.cases ?_ (fun v => ?_) u
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) v <;> rfl
  rw [h]

def peel (i : Fin k) (p : Form (k+4)) : Form (k+2) :=
  .ex (.ex (.and (.eq (.var i.succ.succ.succ.succ) (B.Internal.pairT (.var 0) (.var 1)))
    (p.sub swap)))

theorem peelAt (ρ : Fin k → M) (a b x y : M) {i : Fin k} (eq : ρ i = pair a b)
    (p : Form (k+4)) :
    sat (ext x (ext y ρ)) (peel i p) ↔ sat (ext x (ext y (ext a (ext b ρ)))) p := by
  simp only [peel,sat_ex,sat_and,swapped]
  change (∃ u v, ρ i = pair v u ∧ _) ↔ _
  rw [eq]
  constructor
  · rintro ⟨u,v,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  exact fun h => ⟨b,a,rfl,h⟩

def Reads (l : List M) (P : M → M → Prop) :=
  ∀ {k} (ρ : Fin k → M), Cover l ρ → ∃ p : Form (k+2),
    ∀ x y, sat (ext x (ext y ρ)) p ↔ P x y

theorem compress {l : List M} (h : Reads l P) : ∃ c, Reads [c] P := by
  match l with
  | [] => exact ⟨num 0,fun ρ _ => h ρ (by simp [Cover])⟩
  | [a] => exact ⟨a,h⟩
  | a :: b :: t =>
    apply compress (l := pair a b :: t)
    intro k ρ cover
    obtain ⟨i,hi⟩ := cover _ (.head _)
    have old : Cover (a :: b :: t) (ext a (ext b ρ)) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨0,rfl⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨1,rfl⟩
      obtain ⟨j,e⟩ := cover u (.tail _ hu)
      exact ⟨j.succ.succ,e⟩
    obtain ⟨p,hp⟩ := h _ old
    exact ⟨peel i p,fun x y => (peelAt ρ a b x y hi p).trans (hp x y)⟩
termination_by l.length
decreasing_by simp

theorem one (h : Definable₂ P) : ∃ c, Reads [c] P := by
  obtain ⟨l,h⟩ := h
  apply compress (l := l)
  intro k ρ c
  obtain ⟨p,hp⟩ := h ρ c
  exact ⟨p,fun x y => hp (ext x (ext y Fin.elim0))⟩

end LTF.DESCENT.Packed

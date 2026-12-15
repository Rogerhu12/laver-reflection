import LTF.CHOICE.Scope
import LTF.CHOICE.LocalRelation

/-! An internal formula on the set structure can be tested on its PA
representatives. The coordinate condition is stable under each binder. -/
namespace LTF.CHOICE.GroundCode
open A.Model G DESCENT RULES
variable {M X Γ : Type} [Scope X Γ] [Ops M] [IsPA M] (w : World M X) {n : Nat}

def Tracks (η : (Fin n → M) → Γ) :=
  ∀ v : Γ → X, SlotVar id v → ∃ t, DT (n := n) t ∧ ∀ e, v (η e) = w.read (t e)

theorem rootTracks {t : (Fin n → M) → M} (h : DT t) :
    Tracks w (fun e => w.read (t e)) := by
  intro v a
  cases SlotVar.simple a with
  | param x => exact ⟨_,dt_const (w.quote x),fun _ => (w.read_quote _).symm⟩
  | root => exact ⟨_,h,fun _ => rfl⟩

theorem pushTracks {η : (Fin n → M) → Γ} (h : Tracks w η) :
    Tracks (n := n+1) w (fun e => (w.read (e 0),η (fun i => e i.succ))) := by
  intro v a
  cases SlotVar.extended a with
  | param x => exact ⟨_,dt_const (w.quote x),fun _ => (w.read_quote _).symm⟩
  | top => exact ⟨_,dt_var 0,fun _ => rfl⟩
  | wk d =>
    obtain ⟨t,p,q⟩ := h _ d
    exact ⟨_,Naming.raiseDT p,fun e => q _⟩

theorem pureCode {P : Γ → Prop} (d : TypedPure w.mem id P)
    {η : (Fin n → M) → Γ} (h : Tracks w η) : DP (fun e => P (η e)) := by
  induction d generalizing n with
  | eq a b =>
    obtain ⟨f,p,u⟩ := h _ a
    obtain ⟨g,q,v⟩ := h _ b
    simp only [u,v]
    exact app₂ w.equality p q
  | mem a b =>
    obtain ⟨f,p,u⟩ := h _ a
    obtain ⟨g,q,v⟩ := h _ b
    simp only [u,v]
    exact app₂ w.memDef p q
  | neg _ ih => exact dp_not (ih h)
  | both _ _ ih jh => exact dp_and (ih h) (jh h)
  | either _ _ ih jh => exact dp_or (ih h) (jh h)
  | imp _ _ ih jh => exact dp_imp (ih h) (jh h)
  | iff' _ _ ih jh => exact dp_iff (ih h) (jh h)
  | all _ ih =>
    simp only [allRead w]
    apply dp_all
    exact ih (pushTracks w h)
  | ex _ ih =>
    simp only [exRead w]
    apply dp_ex
    exact ih (pushTracks w h)

theorem pureTwo {R : X → X → Prop}
    (d : TypedPure w.mem id (fun z : X × X => R z.1 z.2)) :
    Definable₂ (fun i j => R (w.read i) (w.read j)) :=
  pureCode w d (pushTracks w (rootTracks w (dt_var (0 : Fin 1))))

theorem pureThree {R : X → X → X → Prop} (d : Formula₃ w.mem R) :
    Definable₃ (fun i j k => R (w.read i) (w.read j) (w.read k)) :=
  pureCode w (d (.top) (.wk .top) (.wk (.wk .root)))
    (pushTracks w (pushTracks w (rootTracks w (dt_var (0 : Fin 1)))))

#print axioms pureThree
end LTF.CHOICE.GroundCode

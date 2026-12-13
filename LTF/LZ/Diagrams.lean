import LTF.LZ.Assignments
import LTF.LZ.Boolean

/-! Uniform diagrams in arbitrary PA models. The mask of visited entries is
a rectangle closed under the requested updates. The sign mask records one
bounded Boolean evaluation for every valuation in that rectangle. -/
namespace LTF.LZ
open LTF.A.Model LTF.B.HeadCheck
open Boolean (smallerOne smallerLeft smallerRight)

variable {M : Type} [Ops M]

def Atoms (s c e : M) : Prop :=
  ∀ i j, (c = two 0 i j → ¬ mark s c e) ∧ (c = two 1 i j → ¬ mark s c e)

def Connectives (p s c e : M) : Prop :=
  ∀ x, (c = one 2 x → mark p x e ∧ (mark s c e ↔ ¬ mark s x e)) ∧
    ∀ y, c = two 3 x y → mark p x e ∧ mark p y e ∧
      (mark s c e ↔ (mark s x e → mark s y e))

def Binders (D : M → M → M → Prop) (b p s c e : M) : Prop :=
  ∀ i y, c = two 4 i y →
    (mark s c e → ∀ x, lt x b → D i y x →
      ∃ v, Update e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬ mark s c e → ∃ x, D i y x ∧
      ∃ v, Update e i x v ∧ mark p y v ∧ ¬ mark s y v)

variable [IsPA M]

/-- Restrict the output on *both* axes. A stray hit outside the rectangle
would itself impose a local rule in the endpoint formula. -/
private theorem mask {P T : M → Prop} (dP : Definable P) (dT : Definable T)
    (q B : M) (bound : ∀ e, P e → lt e B) :
    ∃ s : M, ∀ c e, mark s c e ↔ lt c q ∧ P e ∧ T c := by
  have defn : Definable (fun j : M => ∃ c e, j = pair c e ∧ lt c q ∧ P e ∧ T c) := by
    unfold pair S
    definable
  obtain ⟨s,put,get⟩ := table defn (pair q B)
  refine ⟨s,fun c e => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨a,v,eq,ltq,hv,ha⟩ := get _ h
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨ltq,hv,ha⟩
  · exact put _ (pair_lt_pair h.1 (bound e h.2.1)) ⟨c,e,rfl,h⟩

theorem makeDiagram {q c e b : M} {T : M → Prop}
    (hc : lt c q) (dT : Definable T) (ev : Eval T q) (t : T c) :
    ∃ p s, mark p c e ∧ mark s c e ∧
      ∀ a u, mark p a u → Atoms s a u ∧ Connectives p s a u ∧
        ∀ D : M → M → M → Prop, (∀ i y, D i y (num 0)) → Binders D b p s a u := by
  obtain ⟨B,P,dP,he,bd,upd⟩ := assignmentClosure e q (S b)
  have tr : Definable (fun x : M => x = x) := by definable
  obtain ⟨p,hp⟩ := mask dP tr q B bd
  obtain ⟨s,hs⟩ := mask dP dT q B bd
  have seen {a u} (h : lt a q) (v : P u) : mark p a u :=
    (hp a u).mpr ⟨h,v,rfl⟩
  have sign {a u} (h : lt a q) (v : P u) : mark s a u ↔ T a :=
    ⟨fun m => ((hs a u).mp m).2.2,fun ha => (hs a u).mpr ⟨h,v,ha⟩⟩
  refine ⟨p,s,seen hc he,(sign hc he).mpr t,?_⟩
  intro a u m
  obtain ⟨ha,hu,_⟩ := (hp a u).mp m
  refine ⟨?_,?_,?_⟩
  · intro i j
    constructor
    · rintro rfl h
      exact ev.atom 0 (by decide) i j ha ((sign ha hu).mp h)
    · rintro rfl h
      exact ev.atom 1 (by decide) i j ha ((sign ha hu).mp h)
  · intro x
    constructor
    · rintro rfl
      have hx := lt_trans (smallerOne 2 x) ha
      exact ⟨seen hx hu,(sign ha hu).trans ((ev.neg x ha).trans (not_congr (sign hx hu).symm))⟩
    · rintro y rfl
      have hx := lt_trans (smallerLeft 3 x y) ha
      have hy := lt_trans (smallerRight 3 x y) ha
      refine ⟨seen hx hu,seen hy hu,?_⟩
      rw [sign ha hu,sign hx hu,sign hy hu]
      exact ev.imp x y ha
  · rintro D hzero i y rfl
    have hi := lt_trans (smallerLeft 4 i y) ha
    have hy := lt_trans (smallerRight 4 i y) ha
    have eq := (sign ha hu).trans (ev.all i y ha)
    constructor
    · intro pos x hx _
      obtain ⟨v,hv,f⟩ := upd u hu i hi x (lt_trans hx (lt_succ_self _))
      exact ⟨v,f,seen hy hv,(sign hy hv).mpr (eq.mp pos)⟩
    · intro neg
      obtain ⟨v,hv,f⟩ := upd u hu i hi (num 0) (zero_lt_succ b)
      exact ⟨_,hzero i y,v,f,seen hy hv,fun yes => neg (eq.mpr ((sign hy hv).mp yes))⟩

end LTF.LZ

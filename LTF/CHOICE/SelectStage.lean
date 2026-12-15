import LTF.CHOICE.ScheduleExists

/-! The ground height and both components of the order are determined
by the stage index, even when different histories are used. -/
namespace LTF.CHOICE.Syntax.Recipe
open G
variable (A : Recipe) {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {i γ b g γ' b' g' S t d ν K L U : X} {a c j k : Nat}

def Select (r : X → X → Prop) (i γ b g : X) :=
  ∃ z d ν K L U, A.Defined r i z ∧ Entry r z γ d ν K L U b g

theorem selectCode : Coded (fun r o => A.Select r (o a) (o c) (o j) (o k)) := by
  unfold Select
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both A.definedCode Coded.entry

variable {A}

theorem Select.unique (h : A.Select r i γ b g) (B : Base r) (u : A.Select r i γ' b' g') :
    γ = γ' ∧ b = b' ∧ g = g' := by
  obtain ⟨z,_,_,_,_,_,l,w⟩ := h
  obtain ⟨y,_,_,_,_,_,m,v⟩ := u
  rw [Recursion.unique B A.rule.extendRule l m] at w
  obtain ⟨e,_,_,_,_,_,a,c⟩ := w.unique v
  exact ⟨e,a,c⟩

theorem Log.select (h : A.Log r S t) (B : Base r) (o : Ordinal r t)
    (m : r i t) (u : Fields r S i γ d ν K L U b g) : A.Select r i γ b g := by
  obtain ⟨z,a,e⟩ := u
  exact ⟨z,d,ν,K,L,U,h.defined B o m a,e⟩

theorem Select.move {f : X → Y} (h : A.Select r i γ b g) (E : Collapse.TVMap r s f) :
    A.Select s (f i) (f γ) (f b) (f g) :=
  ((A.selectCode (a := 0) (c := 1) (j := 2) (k := 3)).move E (four i γ b g)).mp h

theorem Select.reflect {f : Y → X} {x : Y} (h : A.Select r (f x) γ b g)
    (B : Base r) (E : Collapse.TVMap s r f) :
    ∃ u v w, A.Select s x u v w ∧ f u = γ ∧ f v = b ∧ f w = g := by
  have a : Coded (fun s z => ∃ u v w, A.Select s (z 0) u v w) := by
    apply Coded.ex
    apply Coded.ex
    apply Coded.ex
    exact A.selectCode
  obtain ⟨u,v,w,m⟩ := (a.move E (fun _ => x)).mpr ⟨γ,b,g,h⟩
  exact ⟨u,v,w,m,(m.move E).unique B h⟩

#print axioms Select.reflect
end LTF.CHOICE.Syntax.Recipe

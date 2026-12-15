import LTF.TOP3.CommandProp

/-! Pointwise projection for changing one name. A time extension is
lifted with the chosen name still installed. This is the only move
required by distribution. The other logical rules use the old world
or one actual change of name. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {A B C U V X Y Z T : Sign F} {n : M}
  {replace : W → W → Prop} {K L : Test F}

local infixr:37 " ⋏ " => Test.both

structure Changes (D : Test F) (replace : W → W → Prop) : Prop where
  same : ∀ {w}, D w → replace w w
  lift : ∀ {w v u n}, F.Step n w v → D w → replace w u →
    ∃ t, F.Step n u t ∧ replace v t

structure Universal (D : Test F) (replace : W → W → Prop)
    (A U : Sign F) (counter : Test F) : Prop where
  rejects : Reject counter U.pos
  read : ∀ {w}, D w → (counter w ↔ ∃ u, replace w u ∧ D u ∧ A.neg u)

theorem Universal.binder (h : Universal D replace A U K) (r : Changes D replace) :
    Binder D A U K := by
  refine ⟨h.rejects,?_⟩
  intro len no w v e p
  obtain ⟨u,g,d,bad⟩ := (h.read p.1).mp p.2
  obtain ⟨t,step,_⟩ := r.lift e p.1 g
  exact no step ⟨d,bad⟩

theorem instantiate (f : Arrow U B X) (h : Universal D replace A U K)
    (sub : ∀ {w}, D w → B.neg w → ∃ u, replace w u ∧ D u ∧ A.neg u) :
    Closes (num 1) (D ⋏ X.neg) := by
  rw [numeral 0]
  apply f.introduce
  intro w _ _ p
  exact h.rejects.clash ((h.read p.1.1).mpr (sub p.1.1 p.2)) p.1.2

theorem sameName (f : Arrow U A X) (h : Universal D replace A U K)
    (r : Changes D replace) : Closes (num 1) (D ⋏ X.neg) :=
  instantiate f h (fun d no => ⟨_,r.same d,d,no⟩)

theorem distribute (f : Arrow X Y T) (g : Arrow A V Y) (h : Arrow A B C)
    (x : Universal D replace C X K) (v : Universal D replace B V L)
    (r : Changes D replace)
    (fresh : ∀ {w u}, D w → replace w u → D u → A.pos w → A.pos u) :
    Closes (num 4) (D ⋏ T.neg) := by
  rw [numeral 3,numeral 2,numeral 1,numeral 0]
  apply f.introduce
  apply g.introduce
  apply Reject.prove (C := V) v.rejects
  intro w z e p
  have dw := p.1.1.1
  obtain ⟨u,m,du,no⟩ := (v.read dw).mp p.2
  obtain ⟨t,j,k⟩ := r.lift e dw m
  have len : F.Step (num 1) u t := by rw [numeral 0]; exact j
  have bad := h.block len (fresh dw m du p.1.2) no
  have hit : K z := (x.read (D.stable e dw)).mpr ⟨_,k,D.stable j du,bad⟩
  exact x.rejects.clash hit (X.pos.stable e p.1.1.2)

theorem equalityRule (f : Arrow X Y T) (g : Arrow A B Y)
    (sub : ∀ {w}, D w → X.pos w → B.neg w → A.neg w) :
    Closes (num 2) (D ⋏ T.neg) := by
  rw [numeral 1,numeral 0]
  apply f.introduce
  apply g.introduce
  exact fun _ p => A.reject.clash p.1.2 (sub p.1.1.1 p.1.1.2 p.2)

#print axioms Universal.binder
#print axioms instantiate
#print axioms distribute
#print axioms equalityRule
end LTF.TOP3.Command

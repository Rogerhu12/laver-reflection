import LTF.TOPJOIN.Wire

/-! A coded record of the graph event uses four labels, all
obtained from its single simultaneous assignment. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}

def four (i i₀ i₁ i₂ : M) := pair i (pair i₀ (pair i₁ i₂))

def WiredAt (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d f r a : M) :=
  ∃ i i₀ i₁ i₂ j u e x y a₀ a₁ a₂ V E,
    r = four i i₀ i₁ i₂ ∧ Input c a j u e ∧
    Env.At d b e i x ∧ Env.At d b e i₀ a₀ ∧ Env.At d b e i₁ a₁ ∧ Env.At d b e i₂ a₂ ∧
    Env.At d b e lower V ∧ Env.At d b e graph E ∧
    (Row T h j ∧ Pinned.Image (slots g p) f j u x y) ∧
    presentIn p raw u x V ∧ presentIn p raw u a₀ E ∧
    Graph.Double g p u x x a₁ ∧ Graph.Double g p u x y a₂ ∧ Graph.Double g p u a₁ a₂ a₀

theorem wiredAtDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d f : M) : Definable₂ (WiredAt c g p d f) := by
  have obs := Graph.doubleDef g p
  have moves := Pinned.imageDef (finite g p) f
  have reads := presentDef g p
  unfold Definable₂ WiredAt four
  repeat' first
    | apply app₄ (inputDef c)
    | apply Env.dpAt
    | apply app₄ moves
    | apply reads.dp
    | apply app₄ obs
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem wiredAt_iff (w : Site c.series (finite g p) d) :
    WiredAt c g p d f (four i i₀ i₁ i₂) (code w) ↔ Wired f i i₀ i₁ i₂ w := by
  constructor
  · rintro ⟨t,t₀,t₁,t₂,j,u,e,x,y,a₀,a₁,a₂,V,E,q,b,i₃,i₄,i₅,i₆,i₇,i₈,⟨_,m⟩,rest⟩
    obtain ⟨rfl,q⟩ := pair_inj q
    obtain ⟨rfl,q⟩ := pair_inj q
    obtain ⟨rfl,rfl⟩ := pair_inj q
    obtain ⟨rfl,rfl,rfl⟩ := (inputAt w).mp b
    exact ⟨x,y,a₀,a₁,a₂,V,E,i₃,i₄,i₅,i₆,i₇,i₈,m,rest⟩
  rintro ⟨x,y,a₀,a₁,a₂,V,E,i₃,i₄,i₅,i₆,i₇,i₈,m,rest⟩
  exact ⟨_,_,_,_,_,_,_,x,y,a₀,a₁,a₂,V,E,rfl,inputPoint w,i₃,i₄,i₅,i₆,i₇,i₈,⟨w.row,m⟩,rest⟩

#print axioms wiredAtDef
end LTF.TOPJOIN

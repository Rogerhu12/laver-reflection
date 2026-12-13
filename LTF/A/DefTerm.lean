import LTF.A.Definable
import LTF.A.Relations

/-! Composition of definable terms and evaluation graphs in a model. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] {n : Nat} {f g h l : (Fin n → M) → M}

theorem dt_pair (a : DT f) (b : DT g) : DT (fun e => pair (f e) (g e)) :=
  dt_mul (dt_pow (dt_const _) a) (dt_add (dt_mul (dt_const _) b) (dt_const _))

theorem dp_bit (a : DT f) (b : DT g) : DP (fun e => bit (f e) (g e)) := by
  have d : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  exact app₂ d a b

theorem dp_mark (a : DT f) (b : DT g) (c : DT h) :
    DP (fun e => mark (f e) (g e) (h e)) :=
  dp_bit a (dt_pair b c)

def Definable₄ (P : M → M → M → M → Prop) :=
  DP (n:=4) (fun e => P (e 0) (e 1) (e 2) (e 3))

theorem app₄ {R : M → M → M → M → Prop} (d : Definable₄ R)
    (a : DT f) (b : DT g) (c : DT h) (e : DT l) :
    DP (fun r => R (f r) (g r) (h r) (l r)) := by
  obtain ⟨ks,arith⟩ := d
  obtain ⟨k₁,f₁⟩ := a
  obtain ⟨k₂,f₂⟩ := b
  obtain ⟨k₃,f₃⟩ := c
  obtain ⟨k₄,f₄⟩ := e
  refine ⟨ks ++ (k₁ ++ (k₂ ++ (k₃ ++ k₄))),fun ρ cov => ?_⟩
  obtain ⟨p,hp⟩ := arith ρ cov.left
  obtain ⟨t₁,h₁⟩ := f₁ ρ cov.right.left
  obtain ⟨t₂,h₂⟩ := f₂ ρ cov.right.right.left
  obtain ⟨t₃,h₃⟩ := f₃ ρ cov.right.right.right.left
  obtain ⟨t₄,h₄⟩ := f₄ ρ cov.right.right.right.right
  let s : Laver.Arith.Sub (_+4) (_+n) := Fin.cases t₁ (fun i =>
    Fin.cases t₂ (fun j => Fin.cases t₃ (fun k =>
      Fin.cases t₄ (fun r => .var (param n r)) k) j) i)
  refine ⟨p.sub s,fun r => ?_⟩
  rw [sat_sub]
  have eq : (fun i => val (join ρ r) (s i)) =
      ext (f r) (ext (g r) (ext (h r) (ext (l r) ρ))) := by
    funext i
    refine Fin.cases (h₁ r) (fun j => ?_) i
    refine Fin.cases (h₂ r) (fun k => ?_) j
    refine Fin.cases (h₃ r) (fun m => ?_) k
    refine Fin.cases (h₄ r) (fun q => ?_) m
    exact join_param ρ r q
  rw [eq]
  exact hp (ext (f r) (ext (g r) (ext (h r) (fun _ => l r))))

set_option maxHeartbeats 1500000 in
theorem tb_def₄ : Definable₄ (TB (M := M)) := by
  unfold Definable₄ TB TClosed TStep Gets Drops DropClosed node mark bit pair S
  definable

theorem dp_tb (a : DT f) (b : DT g) (c : DT h) (d : DT l) :
    DP (fun e => TB (f e) (g e) (h e) (l e)) :=
  app₄ tb_def₄ a b c d

end LTF.A.Model

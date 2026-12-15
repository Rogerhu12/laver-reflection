import LTF.A.Definable

/-! Ternary definability and substitution for the RULES constructions.
The underlying formula witnesses are the existing first-order DP
witnesses; no extra closure principle is assumed. -/
namespace LTF.RULES
open LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

def Definable₃ (R : M → M → M → Prop) :=
  DP (n := 3) (fun e => R (e 0) (e 1) (e 2))

theorem app₃ {R : M → M → M → Prop}
    {f g q : (Fin n → M) → M}
    (defined : Definable₃ R) (a : DT f) (b : DT g) (c : DT q) :
    DP (fun e => R (f e) (g e) (q e)) := by
  obtain ⟨l,u⟩ := defined
  obtain ⟨la,va⟩ := a
  obtain ⟨lb,vb⟩ := b
  obtain ⟨lc,vc⟩ := c
  refine ⟨l ++ (la ++ (lb ++ lc)),fun ρ cover => ?_⟩
  obtain ⟨p,hp⟩ := u ρ cover.left
  obtain ⟨ta,ha⟩ := va ρ cover.right.left
  obtain ⟨tb,hb⟩ := vb ρ cover.right.right.left
  obtain ⟨tc,hc⟩ := vc ρ cover.right.right.right
  let s : Laver.Arith.Sub (_+3) (_+n) :=
    Fin.cases ta (fun i =>
      Fin.cases tb (fun j =>
        Fin.cases tc (fun k => .var (param n k)) j) i)
  refine ⟨p.sub s,fun e => ?_⟩
  rw [sat_sub]
  have reads : (fun i => val (join ρ e) (s i)) =
      ext (f e) (ext (g e) (ext (q e) ρ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha e
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact hb e
      · refine Fin.cases ?_ (fun r => ?_) k
        · exact hc e
        · exact join_param ρ e r
  rw [reads]
  exact hp (ext (f e) (ext (g e) (fun _ => q e)))

end LTF.RULES

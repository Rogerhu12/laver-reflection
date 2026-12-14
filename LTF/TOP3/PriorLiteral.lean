import LTF.TOP3.RowHeight
import LTF.TOP3.BottomRow
import LTF.TOP3.ZeroTest

/-! T3-R. The original selected context rules out two literal rows,
even in unused tails. The comparison is on numerical codes, irrespective
of position, trial length, or the internal instance number. -/
namespace LTF.TOP3.High
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.I.References
open RowHeight (literal)
variable {M : Type} [Ops M] [IsPA M] {d m c : M}

def Contains (d : M) (z : B.ZAx) :=
  ∃ i v, Drops d i (row (num z.form.code) (one 0 (one 7 (num z.code))) v)

private theorem encodeLiteral (z : B.ZAx) :
    (num (literal z) : M) = row (num z.form.code) (one 0 (one 7 (num z.code))) (num 0) := by
  simp only [literal,B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons]
  <;> rfl

theorem Contains.smaller {z : B.ZAx} (occ : Contains d z)
    (less : literal z < B.tapeCode (tail 0)) (bad : ¬ Pieces.Good (num z.form.code : M)) :
    Smaller d (zrow M) := by
  obtain ⟨i,v,drop⟩ := occ
  have ok : Checked (num (literal z) : M) (num z.form.code) :=
    tapeOk (B.single_correct (o := .zf z) rfl)
  have bound : lt (num (literal z) : M) (num (B.tapeCode (tail 0))) := num_lt.mpr less
  have eq : (num (B.tapeCode (tail 0)) : M) = zrow M := numeralSingle 0 (ground 0)
  rw [eq,encodeLiteral] at bound
  rw [encodeLiteral] at ok
  exact ⟨i,_,_,v,drop,.inr ⟨_,rfl⟩,bound,ok,bad⟩

theorem eitherSmaller (occ : Contains d .union ∨ Contains d .power) :
    Smaller d (zrow M) := by
  rcases occ with a|b
  · exact a.smaller RowHeight.unionSmall (BottomRow.unionBad M)
  · exact b.smaller RowHeight.powerSmall (BottomRow.powerBad M)

theorem noSmallRow {ρ : Fin 6 → M} (ctx : SatCtx (ext (single m c) ρ) Pieces.ctx)
    (ok : Checked (single m c) c) : ¬ Smaller (ρ 3) (zrow M) := by
  rintro ⟨i,u,o,v,drop,_,less,chk,bad⟩
  let z := lineEntry u (one 0 o)
  have clip : Cut (pair z v) (pair z (num 0)) := by
    refine ⟨shift z (num 1),v,⟨S z,by rw [shift,mul_one],?_⟩,?_⟩
    · rw [pair,mul_zero,← numeral 0,mul_one,shift,mul_one]
      exact pow_lt_pow_two (lt_succ_self z)
    · rw [pushJoin,joinTape,one_mul,zero_add]
  exact bad (Pieces.prior ctx (lt_of_lt_of_le less (zeroLeast ok))
    ((Segment.suffix drop).cut clip) chk)

theorem excludesLiterals (σ : Fin 8 → M) (sel : SatCtx σ Pieces.selected) :
    ¬ (Contains (σ 5) .union ∨ Contains (σ 5) .power) := by
  let ρ : Fin 6 → M := fun i => σ i.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split] at sel
  obtain ⟨ctx,c,eq,ok,_⟩ := (selected_iff ρ _ _).mp sel
  rw [eq] at ctx
  exact fun a => noSmallRow ctx ok (eitherSmaller a)

theorem high_iff_remaining :
    FixedHigh ↔ ∀ (N : Type) [Ops N] [IsPA N] (τ : Fin 3 → N), Host τ →
      ¬ Contains (τ 0) .union → ¬ Contains (τ 0) .power →
      ∀ m c i v, Checked (single m c) c → Drops (τ 0) i (row c (one 0 (one 8 m)) v) →
        Smaller (τ 0) (single m c) := by
  rw [high_iff_smaller]
  constructor
  · exact fun h N _ _ τ host _ _ => h N τ host
  intro h N _ _ τ host m c i v ok seen
  by_cases a : Contains (τ 0) .union ∨ Contains (τ 0) .power
  · obtain ⟨j,u,o,w,g,r,l,k,b⟩ := eitherSmaller a
    exact ⟨j,u,o,w,g,r,lt_of_lt_of_le l (zeroLeast ok),k,b⟩
  exact h N τ host (fun x => a (.inl x)) (fun x => a (.inr x)) m c i v ok seen

#print axioms excludesLiterals
#print axioms high_iff_remaining
end LTF.TOP3.High

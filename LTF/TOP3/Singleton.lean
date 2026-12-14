import LTF.TOP3.High
import LTF.TOP3.Leaf

/-! T3-R. Reduce the fixed high sequent to a one-row query on the real
proof tape. Only the checked segment is shortened. In particular the
host itself need not pass verification after its older tail is dropped.
The exclusion of these one-row queries is still required. -/
namespace LTF.TOP3.High
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.H6

variable {M : Type} [Ops M] [IsPA M]

private theorem cutCell (z p : M) :
    Cut (pair z p) (pair z (num 0)) := by
  refine ⟨shift z (num 1),p,⟨S z,by rw [shift,mul_one],?_⟩,?_⟩
  · rw [pair,mul_zero,← numeral 0,mul_one,shift,mul_one]
    exact pow_lt_pow_two (lt_succ_self z)
  · rw [pushJoin,joinTape,one_mul,zero_add]

private theorem shorter (z p : M) (h : p ≠ num 0) :
    lt (pair z (num 0)) (pair z p) := by
  rcases zero_or_succ p with e|⟨u,rfl⟩
  · exact (h e).elim
  exact mul_lt_mul_of_pos_left
    (succ_lt_succ (mul_lt_mul_of_pos_left (zero_lt_succ u) zero_lt_two))
    (two_pow_pos z)

def single (m c : M) := row c (one 0 (one 8 m)) (num 0)

/-- This is an occurrence on the original tape. The prefix discarded
from the host and the tail older than this row can both be nonstandard. -/
def OnWire (ρ : Fin 6 → M) (m c : M) :=
  ∃ i v, Drops (ρ 3) i (row c (one 0 (one 8 m)) v)

private theorem tag (ρ : Fin 6 → M) (m c : M) :
    sat (ext m (ext (single m c) ρ)) (I.Instruction.schemeAt (.var 1) (.var 0)) := by
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat]
  exact ⟨c,num 0,rfl⟩

/-- Acceptance here means acceptance at the original internal
conclusion, without assuming that any longer suffix is checked. -/
theorem selected_iff (ρ : Fin 6 → M) (t m : M) :
    SatCtx (ext m (ext t ρ)) Pieces.selected ↔
      SatCtx (ext t ρ) Pieces.ctx ∧
        ∃ c, t = single m c ∧ Checked (single m c) c ∧ OnWire ρ m c := by
  constructor
  · intro sel
    have lower : SatCtx (ext t ρ) (Pieces.active :: Pieces.ctx) :=
      (raise_iff m).mp (fun _ h => sel _ (.tail _ h))
    have ctx : SatCtx (ext t ρ) Pieces.ctx := fun _ h => lower _ (.tail _ h)
    have act : sat (ext t ρ) Pieces.active := lower _ (.head _)
    have segment := (satInTape ρ t).mp ((sat_and ..).mp act).1
    obtain ⟨c,ok⟩ := (sat_ex ..).mp ((sat_and ..).mp act).2
    rw [I.Lines.prf] at ok
    have head : sat (ext m (ext t ρ)) (I.Instruction.schemeAt (.var 1) (.var 0)) :=
      sel _ (.head _)
    simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at head
    obtain ⟨q,p,eq⟩ := head
    change t = row q (one 0 (one 8 m)) p at eq
    obtain ⟨qc,chk⟩ := Leaf.shorten (d := t) (c := c) ok eq
    subst q
    have stuck : p = num 0 := by
      apply Classical.byContradiction
      intro ne
      have sub : Cut t (single m c) := by rw [eq]; exact cutCell _ _
      have less : lt (single m c) t := by rw [eq]; exact shorter _ _ ne
      exact reject _ (tag ρ m c) (c := c) chk (num 0)
        (Pieces.prior ctx less (segment.cut sub) chk)
    have start : Drops t (num 0) (row c (one 0 (one 8 m)) p) := drops_zero.mpr eq.symm
    obtain ⟨j,_,v,_,_,actual,_⟩ := segment.wire start
    exact ⟨ctx,c,by rw [eq,stuck] <;> rfl,chk,add j (num 0),v,actual⟩
  · rintro ⟨ctx,c,rfl,chk,i,v,actual⟩
    have seg : Segment (ρ 3) (single m c) :=
      (Segment.suffix actual).cut (cutCell _ _)
    have act : sat (ext (single m c) ρ) Pieces.active :=
      (sat_and ..).mpr ⟨(satInTape ..).mpr seg,
        (sat_ex ..).mpr ⟨c,(I.Lines.prf (ext c (ext (single m c) ρ)) (.var 1) (.var 0)).mpr chk⟩⟩
    exact ((raise_iff m).mpr (ctx.cons act)).cons (tag ρ m c)

/-- Both directions use the specified height and all quantifiers over
PA models. The prefix condition in Pieces.ctx is retained. -/
theorem high_iff_noWire :
    Proof (Route.Observed :: Pieces.qualified)
      (Pieces.atHeight.inst I.Lines.Reading.height) ↔
    ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (m c : N),
      SatCtx (ext (single m c) ρ) Pieces.ctx → Checked (single m c) c →
        ¬ OnWire ρ m c := by
  rw [high_iff]
  constructor
  · intro bad N _ _ ρ m c ctx chk actual
    have sel := (selected_iff ρ (single m c) m).mpr ⟨ctx,c,rfl,chk,actual⟩
    exact soundCtx bad _ sel rfl
  · intro avoid
    apply I.consequence
    intro N _ _ σ sel _
    let ρ : Fin 6 → N := fun i => σ i.succ.succ
    have split : σ = ext (σ 0) (ext (σ 1) ρ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    rw [split] at sel
    obtain ⟨ctx,c,eq,chk,actual⟩ := (selected_iff ρ _ _).mp sel
    rw [eq] at ctx
    exact avoid N ρ _ c ctx chk actual

#print axioms selected_iff
#print axioms high_iff_noWire
end LTF.TOP3.High

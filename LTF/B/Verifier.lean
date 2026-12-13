import LTF.B.Arithmetic
import LTF.B.RawTape
import LTF.B.Logical
import LTF.B.RawZF
import LTF.B.Concrete

/-! Exact recognition of arbitrary tapes, including noncanonical inputs.
The origin field has separate tags for ZF certificates and numeral certificates. -/
namespace LTF.B
open Laver.Arith
namespace Raw
open LogicCheck

def ax (e : Unary) : A :=
  let o := A.id.hd
  let tag := o.child
  join logical
    (join (meet (test o (.tag 7 [tag])) (zf.comp (.pair tag A.id.tl)))
      (meet (test o (.tag 8 [tag])) (test A.id.tl ((instanceCode e).comp tag))))

theorem ax_iff (e : Unary) (o q : Nat) :
    (ax e).run (cons o q) = 1 ↔
      ∃ v : Origin, ∃ a : Fm, o = v.code ∧ q = a.code ∧ v.read (.te e) = some a := by
  simp only [ax,join_iff,meet_iff,test_iff,A.run_tag,List.map_cons,List.map_nil,
    A.run_comp,A.run_pair,A.child,A.run_hd,A.run_tl,A.run_id,hd_cons,tl_cons,
    instanceCode_run,zf_iff,logical_iff]
  constructor
  · rintro (⟨v,a,ho,hq,hr,_⟩|⟨ho,z,hz,hq⟩|⟨ho,hq⟩)
    · exact ⟨v,a,ho,hq,lift_origin e hr⟩
    · rw [hz] at ho
      exact ⟨.zf z,z.form,ho,hq,rfl⟩
    · exact ⟨.scheme _,instanceAt e _,ho,hq,rfl⟩
  · rintro ⟨v,a,rfl,rfl,h⟩
    cases v with
    | zf z =>
      have ha : z.form = a := Option.some.inj h
      subst a
      right; left
      simp only [Origin.code,node,encList,tl_cons,hd_cons,id_eq]
      exact ⟨trivial,z,rfl,rfl⟩
    | scheme m =>
      have ha : instanceAt e m = a := Option.some.inj h
      subst a
      right; right
      simp only [Origin.code,node,encList,tl_cons,hd_cons,id_eq,and_self]
    | _ => exact .inl ⟨_,_,rfl,rfl,h,by simp⟩

def verify (e : Unary) := raw wf (ax e)

theorem verify_iff (e : Unary) (d q : Nat) :
    (verify e).run (cons d q) = 1 ↔ Prf (.te e) d q = true :=
  raw_iff e wf (ax e) wf_iff (ax_iff e) d q

end Raw

/-- Standalone arithmetic translation of the entire scanning algorithm. -/
def scanForm : Form 2 := (Raw.verify embedding).binary

theorem scanForm_spec (ρ : Env 2) :
    scanForm.eval ρ ↔ Prf_TE (ρ 0) (ρ 1) = true :=
  ((Raw.verify embedding).binary_spec ρ).trans (Raw.verify_iff embedding _ _)

end LTF.B

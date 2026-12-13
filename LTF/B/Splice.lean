import LTF.B.RawMeta
import LTF.B.Verifier
import LTF.B.PrfForm
import LTF.B.Checked

/-! A mixed certificate for two applications of modus ponens.

The left input is a Horn-certified implication. The middle input goes
through the full checker. The final argument is Horn-certified. All
four fields of each record are bound explicitly, along with the two
intermediate formulas. The final tape is determined by those witnesses.
-/
namespace LTF.B.Internal
open Laver.Arith
variable {n m : Nat} {cs : List Clause} {Γ : Context n}

namespace Splice

def result (p u v : RecT n) (a b q : Term n) : Term n :=
  (mpT (mpT p u a (nodeT 3 [b,q])) v b q).tape

theorem sub_result (σ : Sub n m) (p u v : RecT n) (a b q : Term n) :
    (result p u v a b q).sub σ =
      result (p.sub σ) (u.sub σ) (v.sub σ) (a.sub σ) (b.sub σ) (q.sub σ) := rfl

def body (cs : List Clause) (d q : Term n) (p u v : RecT n) (a b : Term n) : Form n :=
  .and (Horn.prov cs (verified p (nodeT 3 [a,nodeT 3 [b,q]])))
    (.and (Raw.checked u a)
      (.and (Horn.prov cs (verified v b)) (.eq d (result p u v a b q))))

theorem sub_body (cs : List Clause) (σ : Sub n m)
    (d q : Term n) (p u v : RecT n) (a b : Term n) :
    (body cs d q p u v a b).sub σ =
      body cs (d.sub σ) (q.sub σ) (p.sub σ) (u.sub σ) (v.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [body, Form.and, Form.sub, Horn.sub_prov, Raw.sub_checked,
    sub_verified, sub_nodeT, List.map_cons, List.map_nil, sub_result]

def block (cs : List Clause) (d q : Term n) (w : Vec 14 n) : Form n :=
  body cs d q
    ⟨w 0, w 1, w 2, w 3⟩
    ⟨w 4, w 5, w 6, w 7⟩
    ⟨w 8, w 9, w 10, w 11⟩ (w 12) (w 13)

theorem sub_block (cs : List Clause) (σ : Sub n m) (d q : Term n) (w : Vec 14 n) :
    (block cs d q w).sub σ = block cs (d.sub σ) (q.sub σ) (VSub σ w) := by
  rw [block, sub_body]
  rfl

def args (p u v : RecT n) (a b : Term n) : Vec 14 n
  | 0 => p.tape
  | 1 => p.span
  | 2 => p.len
  | 3 => p.out
  | 4 => u.tape
  | 5 => u.span
  | 6 => u.len
  | 7 => u.out
  | 8 => v.tape
  | 9 => v.span
  | 10 => v.len
  | 11 => v.out
  | 12 => a
  | _ => b

theorem block_args (cs : List Clause) (d q : Term n) (p u v : RecT n) (a b : Term n) :
    block cs d q (args p u v a b) = body cs d q p u v a b := rfl

theorem horn_checked (h : ∀ c ∈ cs, Horn.Sound (auth TE) c)
    (ρ : Env n) (p : RecT n) (a : Term n)
    (hp : (Horn.prov cs (verified p a)).eval ρ) :
    recordOk TE ((verified p a).eval ρ) = true := by
  have hp' := Horn.prov_sound (auth_zero TE) h ρ _ hp
  rw [eval_verified] at hp' ⊢
  exact (auth_fields TE _ _ _ _).mp hp'

theorem mp_checked (ρ : Env n) (p u : RecT n) (a q : Term n)
    (hp : recordOk TE ((verified p (nodeT 3 [a,q])).eval ρ) = true)
    (hu : recordOk TE ((verified u a).eval ρ) = true) :
    recordOk TE ((verified (mpT p u a q) q).eval ρ) = true := by
  rw [eval_verified, eval_nodeT, List.map_cons, List.map_cons, List.map_nil] at hp
  rw [eval_verified] at hu
  change recordOk TE ((mpT p u a q).eval ρ) = true
  rw [eval_mpT]
  exact recordOk_mp hp hu

theorem body_sound (h : ∀ c ∈ cs, Horn.Sound (auth TE) c)
    (ρ : Env n) (d q : Term n) (p u v : RecT n) (a b : Term n)
    (hc : (body cs d q p u v a b).eval ρ) :
    Prf_TE (d.eval ρ) (q.eval ρ) = true := by
  simp only [body, Form.eval_and, Form.eval] at hc
  obtain ⟨hp,hu,hv,hd⟩ := hc
  have hl := mp_checked ρ p u a (nodeT 3 [b,q])
    (horn_checked h ρ p _ hp) ((Raw.checked_eval ρ u a).mp hu)
  have hr := mp_checked ρ _ v b q hl (horn_checked h ρ v b hv)
  rw [eval_verified] at hr
  rw [hd]
  exact (recordOk_fields_iff.mp hr).1

end Splice

def splice (cs : List Clause) (d q : Term n) : Form n :=
  bind true n 14 (Splice.block cs (upN 14 d) (upN 14 q) (slots n 14))

theorem sub_splice (cs : List Clause) (s : Sub n m) (d q : Term n) :
    (splice cs d q).sub s = splice cs (d.sub s) (q.sub s) := by
  rw [splice, bind_sub, Splice.sub_block, upper_sub, upper_sub, slot_sub]
  rfl

theorem splice_intro (p u v : RecT n) (a b q : Term n)
    (hp : Proof Γ (Horn.prov cs (verified p (nodeT 3 [a,nodeT 3 [b,q]]))))
    (hu : Proof Γ (Raw.checked u a))
    (hv : Proof Γ (Horn.prov cs (verified v b))) :
    Proof Γ (splice cs (mpT (mpT p u a (nodeT 3 [b,q])) v b q).tape q) := by
  let d := Splice.result p u v a b q
  have h := exGive (Γ := Γ) (ids n) (Splice.args p u v a b)
    (Splice.block cs (upN 14 d) (upN 14 q) (slots n 14))
  rw [formIds, Splice.sub_block, upper_join, upper_join, slot_join, tId, tId,
    Splice.block_args] at h
  exact h (.pair hp (.pair hu (.pair hv (.refl _))))

theorem splice_sound (h : ∀ c ∈ cs, Horn.Sound (auth TE) c) (ρ : Env n) (d q : Term n) :
    (splice cs d q).eval ρ → Prf_TE (d.eval ρ) (q.eval ρ) = true := by
  intro hs
  obtain ⟨w, hw⟩ := (eval_bind_ex ρ _).mp hs
  unfold Splice.block at hw
  have r := Splice.body_sound h _ _ _ _ _ _ _ _ hw
  rw [eval_upN, eval_upN] at r
  exact r

end LTF.B.Internal

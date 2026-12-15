import LTF.DESCENT.Logical
import LTF.DESCENT.ZFRun

/-! A second induction on the original proof tape. The predicate is
defined using the internal segment and proof checks. This retains both
clipped components of a splice. -/
namespace LTF.DESCENT.World
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.DESCENT.Code
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {d t q z i j a p : M}

def On (w : World M X) (d t : M) := Segment d t → ∀ q, Checked t q → w.Valid q

def Instances (w : World M X) (d : M) :=
  ∀ m c i v, Drops d i (row c (one 0 (one 8 m)) v) →
    Checked (row c (one 0 (one 8 m)) (num 0)) c → w.Valid c

def ZF (w : World M X) := ∀ z q, Runs B.Raw.zf (pair z q) (num 1) → w.Valid q

theorem segmentDef (d : M) : Definable (Segment d) := by
  let ρ : Fin 6 → M := fun _ => d
  change DP (n := 1) (fun e => Segment (ρ 3) (e 0))
  simp only [← satInTape]
  apply Cutoff.dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  exact dt_const (ρ j)

omit [IsPA M] in
theorem checkedDef : Definable₂ (Checked (M := M)) := by
  unfold Definable₂ Checked
  apply Cutoff.dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  refine Fin.cases ?_ (fun k => Fin.elim0 k) j
  exact dt_var 1

theorem onDef (d : M) : Definable (w.On d) := by
  unfold Definable On
  apply dp_imp (segmentDef d)
  apply dp_all
  apply dp_imp
  · apply app₂ checkedDef <;> apply dt_var
  apply app₁ w.defValid
  apply dt_var

theorem mp {b c : M} (h : w.Valid b) (g : w.Valid (impCode b c)) : w.Valid c :=
  fun e => (w.impAt b c e).mp (g e) (h e)

theorem modus (smaller : ∀ u, lt u t → w.On d u)
    (st : Segment d t) (ok : Checked t q) (e : t = row z (three 1 i j a) p) :
    w.Valid q := by
  obtain ⟨_,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
    (fun _ _ _ _ => True.intro) ⟨num 0,drops_start t⟩ ok e
  have su := st.drop pu.2.2.choose_spec
  have sv := st.drop pv.2.2.choose_spec
  have major : w.Valid (impCode a q) := by
    rcases lhs with h|⟨f,b,s,k,c,eu,hd,hm,hf,hb⟩
    · exact smaller _ h.1 su _ h.2.1
    have sj : Segment d (joinTape b s f) := by
      rw [eu] at su
      exact su.drop (drops_next _ (drops_start _))
    have sf := sj.drop hd
    have sb := sj.cut (c := b) ⟨s,f,metaSpan hm,rfl⟩
    exact w.mp (smaller _ hb.1 sb _ hb.2.1) (smaller _ hf.1 sf _ hf.2.1)
  have minor : w.Valid a := by
    rcases rhs with h|⟨c,s,y,b,ev,_,⟨k,hc⟩,h⟩
    · exact smaller _ h.1 sv _ h.2.1
    exact smaller _ h.1 (sv.cut (c := c) ⟨s,u,certSpan hc,ev⟩) _ h.2.1
  exact w.mp minor major

theorem generalize (smaller : ∀ u, lt u t → w.On d u)
    (st : Segment d t) (ok : Checked t q) (e : t = row z (three 2 i j a) p) :
    w.Valid q := by
  obtain ⟨_,hq,u,du,cu⟩ := generalization ok e
  have su : Segment d u := by
    rw [e] at st
    exact st.drop (drops_next _ du)
  have lu : lt u t := by
    rw [e]
    exact lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
  rw [hq]
  exact w.gen j a (smaller _ lu su _ cu)

end LTF.DESCENT.World

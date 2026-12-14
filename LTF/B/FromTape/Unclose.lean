import LTF.B.FromTape.Closure
import LTF.B.FromTape.Self
import LTF.B.FromTape.SelfSub
import LTF.B.FromTape.ZFAx

/-! Pick a computation of closeA which permits elimination of every
introduced binder by the actual identity substitution. A skipped
binder makes no change to either the formula or the proof. -/
namespace LTF.B.FromTape
open LTF.A.Model HeadCheck
open Raw.ZACode (closeA bindStep)
open Source (impS allS)
open Syntax (Formed)
open WellFormed (fromForm)
variable {M : Type} [Ops M] {p a b i : M}

def Peels (a b : M) : Prop := Formed b ∧ ∀ p, Adds p b → Adds p a

theorem peels_def (a : M) : Definable (Peels a) := by
  change DP (fun e : Fin 1 → M =>
    Formed (e 0) ∧ ∀ p, Adds p (e 0) → Adds p a)
  apply dp_and
  · exact app₁ (Syntax.formed_def (M := M)) (dt_var 0)
  · apply dp_all
    exact dp_imp
      (app₂ (adds_def (M := M)) (dt_var 0) (dt_var 1))
      (app₂ (adds_def (M := M)) (dt_var 0) (dt_const a))

variable [IsPA M]

theorem peelAll (ha : Formed a) (d : Adds p (allS i a)) : Adds p a := by
  have ok := fromForm ha
  have ax := Logical.specRule ok (Self.safe ha i) (SelfSub.sub ha i)
  have wf := fromForm (Syntax.imp (Syntax.all i ha) ha)
  obtain ⟨r,⟨hr,hq,old⟩,_⟩ := d
  obtain ⟨s,⟨hs,hi,keep⟩,_⟩ := Scan.ax hr wf ax
  obtain ⟨t,⟨ht,h,more⟩,pr⟩ := Scan.mp hs ok (keep _ hq) hi
  exact ⟨t,⟨ht,h,fun x hx => more x (keep x (old x hx))⟩,pr⟩

private theorem bindOne (a i b : M) (hb : Peels a b) :
    ∃ v, Runs bindStep (pair a (pair i b)) v ∧ Peels a v := by
  have r := Scan.idRun (pair a (pair i b))
  have ix := Scan.hdRun (Scan.tlRun r)
  have out := Scan.tlRun (Scan.tlRun r)
  obtain ⟨w,hw⟩ := Scan.total Raw.free (pair i a)
  have test := Scan.compRun (Scan.pairRun ix (Scan.hdRun r)) hw
  by_cases e : w = num 1
  · subst w
    refine ⟨allS i b,?_,Syntax.all i hb.1,fun p h => hb.2 p (peelAll hb.1 h)⟩
    exact Scan.ifPos test (Scan.litRun 1 _) (Logical.two 4 ix out)
  · exact ⟨b,Scan.ifNeg test (Scan.litRun 1 _) e out,hb⟩

theorem closable (ha : Formed a) : ∃ u, Runs closeA a u ∧ Peels a u := by
  obtain ⟨n,d⟩ := Scan.total Raw.span a
  let P : M → Prop := fun i => ∃ b, Reach bindStep a a i b ∧ Peels a b
  have dp : Definable P := by
    change DP (fun e : Fin 1 → M =>
      ∃ b, Reach bindStep a a (e 0) b ∧ Peels a b)
    apply dp_ex
    exact dp_and
      (app₂ (reach_def bindStep a a) (dt_var 1) (dt_var 0))
      (app₁ (peels_def a) (dt_var 0))
  suffices h : P n by
    obtain ⟨u,hu,peel⟩ := h
    exact ⟨u,Scan.primRun (Scan.idRun a) d hu,peel⟩
  apply induction_on n dp
  · exact ⟨a,fun _ h => h.1,ha,fun _ h => h⟩
  · rintro i ⟨b,r,hb⟩
    obtain ⟨v,hv,pv⟩ := bindOne a i b hb
    exact ⟨v,r.step hv,pv⟩

theorem sepForm (ha : Formed a) (j : M) : Formed (Source.separation j a) := by
  unfold Source.separation
  exact Syntax.all _ (Syntax.ex _ (Syntax.all _
    (Syntax.equiv (Syntax.memF _ _) (Syntax.conj (Syntax.memF _ _) ha))))

theorem replForm (ha : Formed a) (j : M) : Formed (Source.replacement j a) := by
  unfold Source.replacement
  exact Syntax.all _ (Syntax.imp
    (Syntax.all _ (Syntax.imp (Syntax.memF _ _)
      (Syntax.ex _ (Syntax.conj ha (Syntax.ex _ (Syntax.conj (Syntax.eqF _ _)
        (Syntax.all _ (Syntax.imp ha (Syntax.eqF _ _)))))))))
    (Syntax.ex _ (Syntax.all _ (Syntax.equiv (Syntax.memF _ _)
      (Syntax.ex _ (Syntax.conj (Syntax.memF _ _) ha))))))

theorem deriveSep {j : M} (ha : Formed a) (span : Runs Raw.span a j)
    (hp : Scan.Valid p) : Adds p (Source.separation j a) := by
  obtain ⟨u,hu,formed,peel⟩ := closable (sepForm ha j)
  exact peel p (Scan.ax hp (fromForm formed) (ZFAx.sep (fromForm ha) span hu))

theorem deriveRepl {j : M} (ha : Formed a) (span : Runs Raw.span a j)
    (hp : Scan.Valid p) : Adds p (Source.replacement j a) := by
  obtain ⟨u,hu,formed,peel⟩ := closable (replForm ha j)
  exact peel p (Scan.ax hp (fromForm formed) (ZFAx.repl (fromForm ha) span hu))

end LTF.B.FromTape

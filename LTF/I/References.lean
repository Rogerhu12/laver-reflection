import LTF.I.ReferenceInduction
import LTF.I.ReferencePrior
import LTF.I.ReferenceStandard

/-! Consumer of the segment alternative. Each semantic rule is needed
only at its own instruction in the given tape. The mixed branch uses
the same MP rule twice, at two distinct rows. -/
namespace LTF.I.References
open Laver.Arith (Proof Form Term raiseCtx)
open LTF.A.Model LTF.B.HeadCheck LTF.F.Internal
open LTF.B.Internal (nodeT pairT)

/-- p,a,j,i,q,t,... . No checker is required on the mixed inner MP.
The wire equation locates that row in the original proof. -/
def mpLaw (truth : Form 7) : Form 7 :=
  let rule : Term 12 := nodeT 1 [.var 3,.var 2,.var 1]
  let head := pairT (nodeT 0 [.var 4,rule]) (.var 0)
  let body : Form 12 := .imp (.eq (.var 5) head)
    (.imp (readAt 6 truth (nodeT 3 [.var 1,.var 4]))
      (.imp (readAt 6 truth (.var 1)) (readAt 6 truth (.var 4))))
  .imp inTape (.all (.all (.all (.all (.all body)))))

/-- p,a,x,i,t,... . Truth of the premise is supplied by the prior. -/
def genLaw (truth : Form 7) : Form 7 :=
  let rule : Term 11 := nodeT 2 [.var 3,.var 2,.var 1]
  let q := nodeT 4 [(.var 2 : Term 11),.var 1]
  let head := pairT (nodeT 0 [q,rule]) (.var 0)
  let body : Form 11 := .imp (.eq (.var 4) head)
    (.imp (B.prfAt (.var 4) q) (.imp (readAt 5 truth (.var 1)) (readAt 5 truth q)))
  .imp inTape (.all (.all (.all (.all body))))

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {t u q i j a p : M}

private theorem earlierContext (r : Lines.Reading)
    (g : SatCtx (ext t ρ) r.context) (hu : lt u t) : SatCtx (ext u ρ) r.context := by
  have base : SatCtx (ext t ρ) (raiseCtx r.plan.localCtx) := fun _ h => g _ (.tail _ h)
  have old := (Lines.below_iff ρ t (Lines.valid r.truth)).mp (g _ (.head _))
  exact ((raise_iff u).mpr ((raise_iff t).mp base)).cons
    ((Lines.below_iff ρ u (Lines.valid r.truth)).mpr (fun v hv => old v (lt_trans hv hu)))

private theorem useMP (r : Lines.Reading) (law : Proof r.context (mpLaw r.truth))
    (g : SatCtx (ext t ρ) r.context) (st : Segment (ρ 3) t)
    (e : t = row q (three 1 i j a) p)
    (major : sat (ext (impCode a q) ρ) r.truth) (minor : sat (ext a ρ) r.truth) :
    sat (ext q ρ) r.truth := by
  have h := soundCtx law _ g
  rw [mpLaw,sat,satInTape] at h
  have h' := h st q i j a p
  simp only [sat,satReadAt 6] at h'
  exact h' e major minor

theorem applySegment (r : Lines.Reading) (law : Proof r.context (mpLaw r.truth)) :
    Proof (segmentContext r) (.imp (Instruction.mp (.var 0)) (segmentValid r.truth)) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,j,a,z,p,e⟩ := tag
  change t = row z (three 1 i j a) p at e
  obtain ⟨eq,u,v,pu,_,l,h⟩ := readParts r ctx st e chk
  subst z
  have g : SatCtx (ext t ρ) r.context := fun _ hx => ctx _ (.tail _ hx)
  apply useMP r law g st e
  · rcases l with h|⟨f,b,s,k,c,he,_,_,hf,hb⟩
    · exact h.2.2
    · exact useMP r law (earlierContext r g pu.2.1) (st.drop pu.2.2.choose_spec)
        (q := impCode a q) (i := k) (j := num 0) (a := c) (p := joinTape b s f)
        he hf.2.2 hb.2.2
  · rcases h with h|⟨_,_,_,_,_,_,_,h⟩ <;> exact h.2.2

theorem generalizeSegment (r : Lines.Reading) (law : Proof r.context (genLaw r.truth)) :
    Proof (segmentContext r) (.imp (Instruction.gen (.var 0)) (segmentValid r.truth)) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [Instruction.gen,Instruction.inference,Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,x,a,z,p,e⟩ := tag
  change t = row z (three 2 i x a) p at e
  obtain ⟨eq,hq,u,du,cu⟩ := generalization chk e
  subst z
  subst q
  have su : Segment (ρ 3) u := by
    rw [e] at st
    exact st.drop (drops_next _ du)
  have lu : lt u t := by
    rw [e]
    exact lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
  have minor := onPrior r ctx lu su cu
  have g : SatCtx (ext t ρ) r.context := fun _ hx => ctx _ (.tail _ hx)
  have h := soundCtx law _ g
  rw [genLaw,sat,satInTape] at h
  have h' := h st i x a p
  simp only [sat,Lines.prf,satReadAt 5] at h'
  exact h' e chk minor

/-- A sufficient set of *semantic* sequents. No reference or rechecking
assumption occurs in this adapter. The three origin cases and both laws
are inputs, not asserted for arbitrary interpretations. -/
structure SemanticSteps (r : Lines.Reading) : Prop where
  logical : Proof (segmentContext r) (.imp (Instruction.logical (.var 0)) (segmentValid r.truth))
  zf : Proof (segmentContext r) (.imp (Instruction.zf (.var 0)) (segmentValid r.truth))
  scheme : Proof (segmentContext r) (.imp (Instruction.scheme (.var 0)) (segmentValid r.truth))
  mp : Proof r.context (mpLaw r.truth)
  gen : Proof r.context (genLaw r.truth)

theorem localSegment (r : Lines.Reading) (s : SemanticSteps r) :
    Proof (segmentContext r) (segmentValid r.truth) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [satSegment]
  intro st q chk
  have casesAt := B.HeadCheck.checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) chk
  have split := B.HeadCheck.realize (ext t ρ) casesAt rfl
  change (¬ sat (ext t ρ) (Instruction.logical (.var 0))) →
    (¬ sat (ext t ρ) (Instruction.zf (.var 0))) →
    (¬ sat (ext t ρ) (Instruction.scheme (.var 0))) →
    (¬ sat (ext t ρ) (Instruction.mp (.var 0))) →
    sat (ext t ρ) (Instruction.gen (.var 0)) at split
  have step : sat (ext t ρ) (segmentValid r.truth) := by
    by_cases a : sat (ext t ρ) (Instruction.logical (.var 0))
    · exact soundCtx s.logical _ ctx a
    by_cases b : sat (ext t ρ) (Instruction.zf (.var 0))
    · exact soundCtx s.zf _ ctx b
    by_cases c : sat (ext t ρ) (Instruction.scheme (.var 0))
    · exact soundCtx s.scheme _ ctx c
    by_cases d : sat (ext t ρ) (Instruction.mp (.var 0))
    · exact soundCtx (applySegment r s.mp) _ ctx d
    exact soundCtx (generalizeSegment r s.gen) _ ctx (split a b c d)
  exact (satSegment ρ t r.truth).mp step st q chk

theorem interpret (r : Lines.Reading) (s : SemanticSteps r) :
    Proof r.plan.localCtx (Lines.interpreted r.truth) :=
  segmentReadback r (localSegment r s)

end LTF.I.References

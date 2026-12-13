import LTF.I.ReferenceSegment
import LTF.I.ReferenceAlternative

/-! A local strengthening of the induction, still restricted to the given
tape. It permits checking a subderivation before the older part was
appended. The original suffix prior is kept and used for genuine suffixes.
The strengthening is discharged by induction, not added to the endpoint. -/
namespace LTF.I.References
open Laver.Arith (Proof Form Context Term raiseCtx)
open LTF.A.Model LTF.B.HeadCheck LTF.F.Internal

/-- t,z,r,i,d,a,b. Bind the drop count, host suffix, width, remainder
and exponent. Thus u = t + 2^e * remainder and t < 2^e. -/
def inTape : Form 7 :=
  .ex (.ex (.ex (.ex (.ex (.and (A.Outer.suffix (.var 9) (.var 4) (.var 3))
    (.and (.eq (.var 2) (.pow (.num 2) (.var 0)))
      (.and (.lt (.var 5) (.var 2))
        (.eq (.var 3) (.add (.var 5) (.mul (.var 2) (.var 1)))))))))))

def segmentValid (truth : Form 7) : Form 7 := .imp inTape (unguarded truth)

def segmentContext (r : Lines.Reading) : Context 7 :=
  Code.below (segmentValid r.truth) :: r.context

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {t q z i j p a : M}

theorem satInTape (ρ : Fin 6 → M) (t : M) :
    sat (ext t ρ) inTape ↔ Segment (ρ 3) t := by
  simp only [inTape,sat_ex,sat_and,sat_suffix,sat]
  constructor
  · rintro ⟨k,u,w,b,e,hk,hw,hl,hu⟩
    exact ⟨k,u,hk,w,b,⟨e,hw,hl⟩,hu⟩
  · rintro ⟨k,u,hk,w,b,⟨e,hw,hl⟩,hu⟩
    exact ⟨k,u,w,b,e,hk,hw,hl,hu⟩

theorem satSegment (ρ : Fin 6 → M) (t : M) (truth : Form 7) :
    sat (ext t ρ) (segmentValid truth) ↔
      (Segment (ρ 3) t → ∀ q, Checked t q → sat (ext q ρ) truth) := by
  simp only [segmentValid,unguarded,sat,satInTape,Lines.prf,sat_skip]
  <;> rfl

private theorem plain (ρ : Fin 6 → M) (t : M) (truth : Form 7)
    (h : sat (ext t ρ) (segmentValid truth)) : sat (ext t ρ) (Lines.valid truth) := by
  intro hs q hc
  obtain ⟨k,hk⟩ := (sat_ex ..).mp hs
  have d : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  exact (sat_skip ρ t q truth).mpr ((satSegment ρ t truth).mp h (Segment.suffix d) q
    ((Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hc))

private theorem onPrior (r : Lines.Reading) (ctx : SatCtx (ext t ρ) (segmentContext r))
    {u f : M} (ltu : lt u t) (hu : Segment (ρ 3) u) (hc : Checked u f) :
    sat (ext f ρ) r.truth := by
  by_cases suf : sat (ext u ρ) Lines.suffix
  · have old := (Lines.below_iff ρ t (Lines.valid r.truth)).mp
      (ctx _ (.tail _ (.head _))) u ltu
    exact (sat_skip ρ u f r.truth).mp (old suf f
      ((Lines.prf (ext f (ext u ρ)) (.var 1) (.var 0)).mpr hc))
  · have more := (Lines.below_iff ρ t (segmentValid r.truth)).mp (ctx _ (.head _)) u ltu
    exact (satSegment ρ u r.truth).mp more hu f hc

theorem readParts (r : Lines.Reading) (ctx : SatCtx (ext t ρ) (segmentContext r))
    (st : Segment (ρ 3) t) (e : t = row z (three 1 i j a) p) (ch : Checked t q) :
    q = z ∧ DataAt (reading (some r.truth) ρ) t t p i j a q := by
  obtain ⟨eq,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
    (fun _ _ _ _ => True.intro) ⟨num 0,drops_start t⟩ ch e
  have su := st.drop pu.2.2.choose_spec
  have sv := st.drop pv.2.2.choose_spec
  refine ⟨eq,u,v,pu,pv,?_,?_⟩
  · rcases lhs with h|⟨f,g,s,k,b,eu,hd,hm,hf,hg⟩
    · exact .inl ⟨h.1,h.2.1,onPrior r ctx h.1 su h.2.1⟩
    have sj : Segment (ρ 3) (joinTape g s f) := by
      rw [eu] at su
      exact su.drop (drops_next _ (drops_start _))
    have sf := sj.drop hd
    have sg := sj.cut (c := g) ⟨s,f,metaSpan hm,rfl⟩
    exact .inr ⟨f,g,s,k,b,eu,hd,hm,
      ⟨hf.1,hf.2.1,onPrior r ctx hf.1 sf hf.2.1⟩,
      ⟨hg.1,hg.2.1,onPrior r ctx hg.1 sg hg.2.1⟩⟩
  · rcases rhs with h|⟨c,s,y,b,ev,er,⟨k,hc⟩,h⟩
    · exact .inl ⟨h.1,h.2.1,onPrior r ctx h.1 sv h.2.1⟩
    have sc := sv.cut (c := c) ⟨s,u,certSpan hc,ev⟩
    exact .inr ⟨c,s,y,b,ev,er,⟨k,hc⟩,h.1,h.2.1,onPrior r ctx h.1 sc h.2.1⟩

/-- Use the original prior for the earlier full suffixes, and use the
segment prior only for locally certified fragments. Both place witnesses
are still actual suffixes of the same original proof. -/
theorem segmentMP (r : Lines.Reading) :
    Proof (segmentContext r) (.imp (Lines.table r.truth).mp (decomposedMP (some r.truth))) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  change sat (ext t ρ) (.imp (.and Lines.active (Instruction.mp (.var 0))) (decomposedMP (some r.truth)))
  rw [sat,sat_and]
  rintro ⟨ha,hm⟩
  have hs := ((sat_and ..).mp ha).1
  obtain ⟨k,hk⟩ := (sat_ex ..).mp hs
  have dt : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat] at hm
  obtain ⟨i,j,a,z,p,ht⟩ := hm
  change t = row z (three 1 i j a) p at ht
  rw [decomposedMP,retain,sat]
  intro q
  rw [sat,sat_and,sat_lift,sat_and]
  intro hq
  have hc := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hq
  obtain ⟨eq,u,v,pu,pv,lhs,rhs⟩ := readParts r ctx (Segment.suffix dt) ht hc
  subst z
  refine ⟨hs,hq,realizeData ρ t q i j a p _ ht ⟨u,v,?_,?_,lhs,rhs⟩⟩
  · exact ⟨pu.1,pu.2.1,_,chainDrops dt pu.2.2.choose_spec⟩
  · exact ⟨pv.1,pv.2.1,_,chainDrops dt pv.2.2.choose_spec⟩

/-- Strengthen just the induction invariant. After one local segment
step, the conclusion has exactly the type consumed by Lines.conclude. -/
theorem segmentInduction (r : Lines.Reading)
    (step : Proof (segmentContext r) (segmentValid r.truth)) :
    Proof r.plan.localCtx (.all (Code.below (Lines.valid r.truth))) := by
  let P := segmentValid r.truth
  let Γ := r.plan.localCtx
  have useStep : Proof (Code.below P :: raiseCtx Γ) P := by
    apply consequence
    intro M _ _ σ ctx
    obtain ⟨ρ,t,rfl⟩ := splitEnv σ
    have st := ctx _ (.head _)
    have old : sat (ext t ρ) (Code.below (Lines.valid r.truth)) := by
      apply (Lines.below_iff ρ t _).mpr
      intro u hu
      exact plain ρ u r.truth ((Lines.below_iff ρ t P).mp st u hu)
    have tail : SatCtx (ext t ρ) (raiseCtx Γ) := fun _ hx => ctx _ (.tail _ hx)
    exact soundCtx step _ ((tail.cons old).cons st)
  have all : Proof Γ (.all (Code.below P)) :=
    ((Proof.base (Laver.Arith.Peano.induction (Code.below P))).mp (Lines.base Γ P)).mp
      (.gen (.intro ((Lines.append Γ P).mp useStep)))
  apply consequence
  intro M _ _ ρ ctx t
  apply (Lines.below_iff ρ t _).mpr
  intro u hu
  exact plain ρ u r.truth ((Lines.below_iff ρ t P).mp (soundCtx all ρ ctx t) u hu)

theorem segmentReadback (r : Lines.Reading)
    (step : Proof (segmentContext r) (segmentValid r.truth)) :
    Proof r.plan.localCtx (Lines.interpreted r.truth) :=
  Lines.conclude (p := r.plan) (truth := r.truth) (segmentInduction r step)

end LTF.I.References

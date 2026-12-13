import LTF.H6.Fixed
import LTF.H6.FreeGen
import LTF.I.ReferenceInduction

/-! Internal proof segments in the budgeted trial context. The smaller
certified components need not themselves be checked after appending a
tail. Use both actual cuts in the mixed MP case. -/
namespace LTF.H6.Pieces
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck LTF.F.Internal LTF.I.References
open LTF.I.Lines (valid interpreted)
variable {M : Type} [Ops M] [IsPA M]

def ctx := Code.below (segmentValid truth) :: Time.context r
def Origin (tag : Form 7) := Proof ctx (.imp tag (segmentValid truth))

def Good (a : M) := Free.Valid (Tower.names (num 0)) (Choice.chart Tower.selector) a

theorem read (ρ : Fin 6 → M) (c : M) : sat (ext c ρ) truth ↔ Good c :=
  Free.holdsAt _ (LaverReflection.N 0) Tower.selector (LaverReflection.slot 6)

theorem prior {ρ : Fin 6 → M} {t : M} (g : SatCtx (ext t ρ) ctx)
    {u c : M} (l : lt u t) (s : Segment (ρ 3) u) (p : Checked u c) : Good c :=
  (read _ _).mp ((satSegment ρ u truth).mp
    ((I.Lines.below_iff ρ t (segmentValid truth)).mp (g _ (.head _)) u l) s c p)

theorem modus : Origin (I.Instruction.mp (.var 0)) := by
  unfold Origin
  apply I.consequence
  intro N _ _ σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [I.Instruction.mp,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,j,a,z,p,e⟩ := tag
  change t = row z (three 1 i j a) p at e
  obtain ⟨_,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
    (fun _ _ _ _ => True.intro) ⟨num 0,drops_start t⟩ chk e
  have su := st.drop pu.2.2.choose_spec
  have sv := st.drop pv.2.2.choose_spec
  have major : Good (impCode a q) := by
    rcases lhs with h|⟨f,b,s,k,c,eu,hd,hm,hf,hb⟩
    · exact prior g h.1 su h.2.1
    have sj : Segment (ρ 3) (joinTape b s f) := by
      rw [eu] at su
      exact su.drop (drops_next _ (drops_start _))
    have sf := sj.drop hd
    have sb := sj.cut (c := b) ⟨s,f,metaSpan hm,rfl⟩
    exact Free.mp (prior g hb.1 sb hb.2.1) (prior g hf.1 sf hf.2.1)
  have minor : Good a := by
    rcases rhs with h|⟨c,s,y,b,ev,_,⟨k,hc⟩,h⟩
    · exact prior g h.1 sv h.2.1
    exact prior g h.1 (sv.cut (c := c) ⟨s,u,certSpan hc,ev⟩) h.2.1
  exact (read ρ q).mpr (Free.mp minor major)

theorem generalize : Origin (I.Instruction.gen (.var 0)) := by
  unfold Origin
  apply I.consequence
  intro N _ _ σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [I.Instruction.gen,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,x,a,z,p,e⟩ := tag
  change t = row z (three 2 i x a) p at e
  obtain ⟨_,hq,u,du,cu⟩ := generalization chk e
  have su : Segment (ρ 3) u := by
    rw [e] at st
    exact st.drop (drops_next _ du)
  have lu : lt u t := by
    rw [e]
    exact lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
  rw [hq]
  exact (read _ _).mpr (Free.gen x (prior g lu su cu))

theorem dispatch
    (logic : Origin (I.Instruction.logical (.var 0)))
    (zf : Origin (I.Instruction.zf (.var 0)))
    (scheme : Origin (I.Instruction.scheme (.var 0))) :
    Proof ctx (segmentValid truth) := by
  apply I.consequence
  intro N _ _ σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [satSegment]
  intro st q chk
  have casesAt := B.HeadCheck.checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) chk
  have split := B.HeadCheck.realize (ext t ρ) casesAt rfl
  change (¬ sat (ext t ρ) (I.Instruction.logical (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.zf (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.scheme (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.mp (.var 0))) →
    sat (ext t ρ) (I.Instruction.gen (.var 0)) at split
  have step : sat (ext t ρ) (segmentValid truth) := by
    by_cases a : sat (ext t ρ) (I.Instruction.logical (.var 0))
    · exact soundCtx logic _ g a
    by_cases b : sat (ext t ρ) (I.Instruction.zf (.var 0))
    · exact soundCtx zf _ g b
    by_cases c : sat (ext t ρ) (I.Instruction.scheme (.var 0))
    · exact soundCtx scheme _ g c
    by_cases d : sat (ext t ρ) (I.Instruction.mp (.var 0))
    · exact soundCtx modus _ g d
    exact soundCtx generalize _ g (split a b c d)
  exact (satSegment ρ t truth).mp step st q chk

theorem suffix (ρ : Fin 6 → M) (t : M)
    (h : sat (ext t ρ) (segmentValid truth)) : sat (ext t ρ) (valid truth) := by
  intro hs q hc
  obtain ⟨k,hk⟩ := (sat_ex ..).mp hs
  have d : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  exact (I.sat_skip ρ t q truth).mpr ((satSegment ρ t truth).mp h (Segment.suffix d) q
    ((I.Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hc))

theorem interpret (step : Proof ctx (segmentValid truth)) :
    Proof (Time.localCtx r.plan) (interpreted truth) := by
  let P := segmentValid truth
  let Γ := Time.localCtx r.plan
  have useStep : Proof (Code.below P :: raiseCtx Γ) P := by
    apply I.consequence
    intro N _ _ σ g
    obtain ⟨ρ,t,rfl⟩ := splitEnv σ
    have st := g _ (.head _)
    have old : sat (ext t ρ) (Code.below (valid truth)) := by
      apply (I.Lines.below_iff ρ t (valid truth)).mpr
      intro u hu
      exact suffix ρ u ((I.Lines.below_iff ρ t P).mp st u hu)
    have tail : SatCtx (ext t ρ) (raiseCtx Γ) := fun _ hx => g _ (.tail _ hx)
    exact soundCtx step _ ((tail.cons old).cons st)
  have all : Proof Γ (.all (Code.below P)) :=
    ((Proof.base (Laver.Arith.Peano.induction (Code.below P))).mp (I.Lines.base Γ P)).mp
      (.gen (.intro ((I.Lines.append Γ P).mp useStep)))
  apply Time.concludeAt (.hyp (.tail _ (.tail _ (.head _))))
  apply I.consequence
  intro N _ _ ρ g t
  apply (I.Lines.below_iff ρ t _).mpr
  intro u hu
  exact suffix ρ u ((I.Lines.below_iff ρ t P).mp (soundCtx all ρ g t) u hu)

#print axioms modus
#print axioms generalize
#print axioms interpret
end LTF.H6.Pieces

import LTF.I.ReferenceAlternative

/-! Specialize the original prior wherever the checker is already on
a full suffix. In the mixed case this includes the inner implication,
two real drops further into the same tape. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck
open LTF.B.Internal (pairT nodeT)

def suffixRead (truth : Form 7) : Form 7 :=
  retain (.ex (.ex (.ex (.ex (.ex (.ex (parts (some truth) none)))))))

theorem mpSuffixPrior (r : Lines.Reading) :
    Proof r.context (.imp (Lines.table r.truth).mp (suffixRead r.truth)) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  change sat (ext t ρ) (.imp (.and Lines.active (Instruction.mp (.var 0))) (suffixRead r.truth))
  rw [sat,sat_and]
  rintro ⟨ha,hm⟩
  have hs := ((sat_and ..).mp ha).1
  obtain ⟨k,hk⟩ := (sat_ex ..).mp hs
  have dt : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  have useOld {w f : M} (ltw : lt w t) (suf : ∃ n, Drops (ρ 3) n w) (c : Checked w f) :
      sat (ext f ρ) r.truth := by
    obtain ⟨n,hw⟩ := suf
    have atW : sat (ext w ρ) Lines.suffix := by
      rw [Lines.suffix,sat_ex]
      exact ⟨n,(sat_suffix ..).mpr hw⟩
    have hv := (Lines.below_iff ρ t (Lines.valid r.truth)).mp (ctx _ (.head _)) w ltw
    exact (sat_skip ρ w f r.truth).mp (hv atW f
      ((Lines.prf (ext f (ext w ρ)) (.var 1) (.var 0)).mpr c))
  simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat] at hm
  obtain ⟨i,j,a,z,p,ht⟩ := hm
  change t = row z (three 1 i j a) p at ht
  rw [suffixRead,retain,sat]
  intro q
  rw [sat,sat_and,sat_lift,sat_and]
  intro hq
  have hc : Checked t q := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hq
  obtain ⟨eq,u,v,pu,pv,hu,hv⟩ := decompose (P := fun _ => True)
    (fun _ _ _ _ => True.intro) ⟨k,dt⟩ hc ht
  subst z
  refine ⟨hs,hq,?_⟩
  simp only [sat_ex]
  refine ⟨i,j,a,p,u,v,?_⟩
  simp only [parts,sat_and,satPlace,satUnion]
  refine ⟨ht,pu,pv,?_,?_⟩
  · rcases hu with hl|⟨f,g,s,n,b,he,hd,_,hf,hg⟩
    · left
      rw [satAvailable 8]
      exact ⟨hl.1,hl.2.1,useOld hl.1 pu.2.2 hl.2.1⟩
    right
    have sf : ∃ l, Drops (ρ 3) l f := by
      obtain ⟨m,h⟩ := pu.2.2
      rw [he] at h
      exact ⟨_,chainDrops h (drops_next _ hd)⟩
    simp only [sat_ex]
    refine ⟨f,g,s,n,b,?_⟩
    simp only [innerParts,sat_and,sat_suffix,satAvailable 13]
    exact ⟨he,hd,⟨hf.1,hf.2.1,useOld hf.1 sf hf.2.1⟩,hg⟩
  · rcases hv with hr|⟨c,s,y,w,he,eh,_,hc⟩
    · left
      rw [satAvailable 8]
      exact ⟨hr.1,hr.2.1,useOld hr.1 pv.2.2 hr.2.1⟩
    right
    simp only [sat_ex]
    refine ⟨c,s,y,w,?_⟩
    simp only [appendedAt,sat_and,satAvailable 12]
    exact ⟨he,eh,hc⟩

end LTF.I.References

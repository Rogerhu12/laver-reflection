import LTF.LA34.SegmentPrior
import LTF.LA34.FixedTruth

/-! Two applications at a splice. In each application, retain the
component checker until after formation of the antecedent has been
established. Never recheck an extended Horn proof. -/
namespace LTF.LA34.Segments
open Laver.Arith (Form Proof)
open LTF.A.Model LTF.B.HeadCheck LTF.Endpoint (r)
open LTF.I (consequence)
open LTF.I.Instruction (mp gen)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {M : Type} [Ops M] [IsPA M]

private theorem acquire {ρ : Fin 6 → M} {t u c : M}
    (g : SatCtx (ext t ρ) ctx) (seg : Segment (ρ 3) u)
    (check : Available (fun _ => True) t u c) :
    Formed c ∧ ValidAt (domain ρ) c :=
  ⟨checkedFormed check.2.1,(truthAt ρ c).mp (earlier g check.1 seg check.2.1)⟩

theorem splice {ρ : Fin 6 → M} {t u q : M} (geo : Geometry)
    (g : SatCtx (ext t ρ) ctx) (su : Segment (ρ 3) u)
    (left : LeftCase (fun _ => True) t u q) : ValidAt (domain ρ) q := by
  rcases left with direct|⟨f,b,s,k,c,eq,df,run,hf,hb⟩
  · exact (acquire g su direct).2
  have sj : Segment (ρ 3) (joinTape b s f) := by
    rw [eq] at su
    exact geo.drop su (drops_next _ (drops_start _))
  have sf := geo.drop sj df
  have sb := geo.cut (c := b) sj ⟨s,f,geo.meta run,rfl⟩
  obtain ⟨wf,vc⟩ := acquire g sb hb
  exact applyAt (defaultIn ρ) wf vc (acquire g sf hf).2

theorem application {ρ : Fin 6 → M} {t p i j a q : M} (geo : Geometry)
    (g : SatCtx (ext t ρ) ctx) (st : Segment (ρ 3) t)
    (parts : DataAt (fun _ => True) t t p i j a q) : ValidAt (domain ρ) q := by
  obtain ⟨u,v,pu,pv,left,right⟩ := parts
  have su := geo.drop st pu.2.2.choose_spec
  have sv := geo.drop st pv.2.2.choose_spec
  have major := splice geo g su left
  have minor : Formed a ∧ ValidAt (domain ρ) a := by
    rcases right with direct|⟨c,s,y,z,eq,_,⟨k,hk⟩,part⟩
    · exact acquire g sv direct
    have sc := geo.cut (c := c) sv ⟨s,u,geo.width hk,eq⟩
    exact acquire g sc part
  exact applyAt (defaultIn ρ) minor.1 minor.2 major

omit [IsPA M] in
theorem split (σ : Fin 7 → M) : ∃ ρ : Fin 6 → M, ∃ t, σ = ext t ρ := by
  refine ⟨fun i => σ i.succ,σ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem mpStep (geo : Geometry) :
    Proof ctx (.imp (mp (.var 0)) (segmentValid r.truth)) := by
  apply consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := split σ
  rw [sat,segmentAt]
  intro tag st q chk
  simp only [I.Instruction.mp,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,j,a,z,p,e⟩ := tag
  change t = row z (three 1 i j a) p at e
  have parts := (geo.parts chk e).2
  exact (truthAt ρ q).mpr (application geo g st parts)

/-- The auxiliary environment is used solely to invert the syntactic
sequent for a tape regarded as its own suffix. Reading the result always
uses the original six slots. -/
private theorem ownRef (refs : Proof [] Input.gen) (ρ : Fin 6 → M) (t q : M)
    (tag : sat (ext t ρ) (gen (.var 0))) (chk : Checked t q) :
    ∃ i a, q = binaryCode 4 i a ∧ Earlier t t a := by
  let η : Fin 6 → M := fun _ => t
  have suf : sat (ext t η) I.Lines.suffix := by
    rw [I.Lines.suffix,sat_ex]
    exact ⟨num 0,(sat_suffix ..).mpr (drops_start t)⟩
  have proof := (I.Lines.prf (ext q (ext t η)) (.var 1) (.var 0)).mpr chk
  have active : sat (ext t η) I.Lines.active :=
    (sat_and ..).mpr ⟨suf,(sat_ex ..).mpr ⟨q,proof⟩⟩
  have same : sat (ext t η) (gen (.var 0)) := by
    simp only [I.Instruction.gen,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag ⊢
    exact tag
  exact genAt refs η t q ((sat_and ..).mpr ⟨active,same⟩) proof

theorem genStep (geo : Geometry) (refs : Proof [] Input.gen) :
    Proof ctx (.imp (gen (.var 0)) (segmentValid r.truth)) := by
  apply consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := split σ
  rw [sat,segmentAt]
  intro tag st q chk
  obtain ⟨i,a,eq,u,j,d,sm,h⟩ := ownRef refs ρ t q tag chk
  have minor := earlier g sm (geo.drop st d) h
  rw [eq]
  exact (truthAt ρ _).mpr (universal i (defaultIn ρ) ((truthAt ρ a).mp minor))

#print axioms application
#print axioms mpStep
#print axioms genStep
end LTF.LA34.Segments

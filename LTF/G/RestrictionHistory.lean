import LTF.G.RestrictionUnit

/-! A record picked by E.make carries every in-scope query and the
whole copy row at once. All quantifiers below are object-language
quantifiers, including those in the agreement of the two paths. -/
namespace LTF.G.Restriction
open Laver.Arith
open LTF.A.Model
open LTF.I (Query Levels consequence)
open LTF.E.Coded (restriction)
open LTF.F.Internal (skip)

set_option maxRecDepth 4096

/-- The lookup in Z and the independent lookup in the trial agree
before taking a least path value and after cutting the labels. -/
def agreement : Form 9 :=
  .and (.all (.iff route (skip UnitPA.Coded.path)))
    (.all (.iff cutZ (skip original.old)))

theorem agreesInPA (Γ : Context 8) :
    Proof Γ (.all (.imp restriction.record agreement)) := by
  apply consequence
  intro M _ _ ρ _ Z hz
  apply (sat_and ..).mpr
  constructor
  · intro p
    exact (sat_iff ..).mpr ((route_iff ρ Z hz p).trans
      (I.sat_skip ρ Z p UnitPA.Coded.path).symm)
  · intro y
    exact (sat_iff ..).mpr ((cut_iff ρ Z y hz).trans (I.sat_skip ρ Z y original.old).symm)

/-- The query context keeps Z below k,x,y. Check the entire tail,
qualification at the answer, both low inputs, range and the gate. -/
def visits : Form 9 :=
  .all (.all (.all (.imp (Query.insertRecord restriction.scope)
    (.and (.and restriction.limits restriction.qualified) restriction.inputs))))

variable {Γ : Context 8}

theorem visitsInPA (domain : restriction.Domain Γ) :
    Proof Γ (.all (.imp restriction.record visits)) := by
  have time := E.Coded.time Γ
  have inputs : Proof (restriction.queryCtx Γ) restriction.inputs :=
    (Proof.intro domain).mp time
  exact .gen (.intro (.gen (.gen (.gen (.intro (.pair time inputs))))))

/-- The first three projections are H5's record, replies and success.
The remaining checks refer to the same witness, even for times other
than the existentially selected one. -/
def history (a : Levels) : Form 9 :=
  .and (replies restriction) (.and found (.and (rowEq a)
    (.and descriptor (.and agreement (.and visits (.and focused positive))))))

def witnessed (a : Levels) : Form 8 := .ex (.and restriction.record (history a))

/-- Transport the full certificate to any E descriptor for this trial.
Use the permitted time only after identifying that descriptor. -/
theorem everyHistory {a : Levels} (domain : restriction.Domain Γ)
    (live : Proof Γ available) (h : Proof (restriction.law :: Γ) (certificate a)) :
    Proof (restriction.law :: Γ) (.all (.imp restriction.record (history a))) := by
  apply consequence
  intro M _ _ ρ ctx Z hz
  have c : SatCtx ρ Γ := fun _ hp => ctx _ (.tail _ hp)
  have w := soundCtx h ρ ctx
  rw [certificate, sat_ex] at w
  obtain ⟨W,u⟩ := w
  obtain ⟨hw,rest⟩ := (sat_and ..).mp u
  have e := determined ρ Z W hz hw
  subst W
  obtain ⟨ans,v⟩ := (sat_and ..).mp rest
  obtain ⟨part,b⟩ := (sat_and ..).mp v
  obtain ⟨pos,row⟩ := (sat_and ..).mp b
  obtain ⟨k,hk⟩ := (sat_ex ρ permitted).mp (soundCtx live ρ c)
  have scope := (I.sat_skip ρ Z k permitted).mpr hk
  have success : sat (ext Z ρ) found :=
    (sat_ex ..).mpr ⟨k,(sat_and ..).mpr ⟨scope,pos k scope⟩⟩
  have fields := soundCtx (descriptorInPA Γ) ρ c Z hz
  have ag := soundCtx (agreesInPA Γ) ρ c Z hz
  have vs := soundCtx (visitsInPA domain) ρ c Z hz
  simp only [history, sat_and]
  exact ⟨ans,success,row,fields,ag,vs,part,pos⟩

/-- Start with E's independently constructed witness. -/
theorem fromMake {a : Levels} (make : restriction.Make Γ)
    (all : Proof Γ (.all (.imp restriction.record (history a)))) :
    Proof Γ (witnessed a) := by
  apply consequence
  intro M _ _ ρ ctx
  obtain ⟨Z,hz⟩ := (sat_ex ..).mp (soundCtx make ρ ctx)
  exact (sat_ex ..).mpr ⟨Z,(sat_and ..).mpr ⟨hz,soundCtx all ρ ctx Z hz⟩⟩

theorem image {a : Levels} (h : Proof Γ (witnessed a)) : a.Unit Γ := by
  change Proof Γ (.ex (rowEq a))
  apply Proof.exE h
  exact D.Internal.repack
    (Proof.here (.and restriction.record (history a)) _).snd.snd.snd.fst

#check agreesInPA
#check visitsInPA
#check everyHistory
#check fromMake
#check image
#print axioms agreesInPA
#print axioms visitsInPA
#print axioms everyHistory
#print axioms fromMake
#print axioms image

end LTF.G.Restriction

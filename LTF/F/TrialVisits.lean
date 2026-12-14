import LTF.F.AtVisits
import LTF.F.RootMasks

/-! Realize every arithmetic group in one failing trial. The remaining
fields of the auxiliary list are free for an additional test. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

def env (ρ : Fin 3 → M) (i r u z j : M) :=
  ext j (ext z (ext u (ext r (ext i ρ))))

theorem makeGroup (test : Form 8) (ρ : Fin 3 → M) (i r u z j t m : M)
    (hb : ρ 2 = pair t m) (a : Assembled (ext z (ext r (ext i ρ))) t j)
    (mask : sat (env ρ i r u z j) (Group.masks graphs))
    (extra : sat (env ρ i r u z j) test) :
    sat (env ρ i r u z j) (groups test) := by
  rw [groups,Group.test,sat_and,sat_and]
  refine ⟨⟨mask,extra⟩,?_⟩
  simp only [Group.tagged, Group.layout, Group.parameter, Group.witness,
    sat_and, sat_ex, sat, dropAt, getAt, history, qualifiedAt, val]
  intro t' m' h
  have e : ρ 2 = pair t' m' := h
  have f := (pair_inj (e.symm.trans hb)).1
  subst t'
  exact a

theorem trialGroupAt (ρ : Fin 3 → M) (i r u z j : M)
    (h : sat (ext r (ext i ρ)) failed) :
    sat (env ρ i r u z j) trialGroup := by
  rw [trialGroup,sat_sub]
  have e : (fun t : Fin 5 => val (env ρ i r u z j) (.var ⟨t.val+3,by omega⟩)) =
      ext r (ext i ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]
  exact h

theorem failureAt (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (i : M) :
    ∃ r, sat (ext r (ext i ρ)) failed := by
  have h : sat ρ I.datum.fails := ctx _ (.head _)
  rw [Triple.fails,sat] at h
  exact (sat_ex ..).mp (h i)

/-- The suffix, all paths, both masks and all indices are simultaneous.
In particular no independent choice of trial is made at a group. -/
theorem arithmeticGroups (ρ : Fin 3 → M) (ha : sat ρ I.datum.accepted)
    (i r : M) (hf : sat (ext r (ext i ρ)) failed) :
    ∃ z B p q t m, ρ 2 = pair t m ∧ Drops z t (ρ 1) ∧
      (∀ j, lt j t → Gets z j (num 0)) ∧ ¬ mark q m z ∧
      ∀ rest j, sat (env ρ i r (pair B (pair p (pair q rest))) z j) (groups trialGroup) := by
  obtain ⟨t,m,z,hb,hz,hg,a⟩ := zeroAssembly ρ r i ha hf
  obtain ⟨B,p,q,acc,hm,small,seen⟩ := rootTable ρ z t m ha hb hz
  refine ⟨z,B,p,q,t,m,hb,hz,hg,
    negativeRoot ρ r i z t m B p q hf hb hz a (accurateChecked acc) hm small seen,?_⟩
  intro rest j
  exact makeGroup trialGroup ρ i r _ z j t m hb (a j)
    (masksOfAccurate ρ j z rest r i acc hm small seen hb) (trialGroupAt ρ i r _ z j hf)

theorem fixedBundle (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (i : M) :
    Bundle trialGroup ρ i := by
  obtain ⟨r,hf⟩ := failureAt ρ ctx i
  obtain ⟨z,B,p,q,_,_,_,_,_,_,h⟩ := arithmeticGroups ρ (ctx _ (.tail _ (.head _))) i r hf
  exact ⟨r,pair B (pair p (pair q (num 0))),z,hf,fun j _ => h (num 0) j⟩

theorem missed :
    Proof I.Schedule.bad (Stages.missed (offer trialGroup) fixedRun (groups trialGroup)) :=
  noMiss trialGroup (fun _ _ _ => fixedBundle)

theorem fixedPoints : Proof I.Schedule.bad (Stages.points fixedRun (groups trialGroup)) :=
  Stages.every Joint.order (offer trialGroup) fixedRun (groups trialGroup)
    (selected trialGroup) missed

theorem fixedCover (item : Form 5) :
    Proof I.Schedule.bad (.all (.ex (groupPlan item trialGroup).schedule.batch.cover)) :=
  simultaneous item (groups trialGroup) fixedRun fixedLive fixedPoints

theorem fixedExtend (item : Form 5) : (groupPlan item trialGroup).Extend :=
  Stages.merge _ (fixedCover item)

#check missed
#check fixedPoints
#check fixedCover
#check fixedExtend
#print axioms arithmeticGroups
#print axioms missed
#print axioms fixedPoints
#print axioms fixedCover
#print axioms fixedExtend
end LTF.F.Live

import LTF.TOP3.Host
import LTF.SUPPLY.OutputClosed

/-! T3-R. The host's original batch from one trial at the precise
length charged to its accepted tape. The same trial is reused in
both names tests. No supply at shorter or longer lengths is used. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.F.Live LTF.SUPPLY.Blank
open LTF.H6.Binders (TrialAt)
variable {M : Type} [Ops M] [IsPA M]

def Test (ρ : Fin 3 → M) :=
  ∃ u, sat (ext u (ext (val ρ H6.Time.count) ρ)) I.datum.trial

private theorem namesAtCount {ρ : Fin 3 → M} (test : Test ρ) (t m : M) :
    ∃ u, TrialAt (ext m (ext t ρ)) u := by
  obtain ⟨u,tr⟩ := test
  let i := val ρ H6.Time.count
  refine ⟨u,?_⟩
  have eq : ext u (ext i (ext (ρ 0) (ext (ρ 1) (ext (ρ 2) Fin.elim0)))) =
      ext u (ext i ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (ext u (ext i (ext (ρ 0) (ext (ρ 1) (ext (ρ 2) Fin.elim0))))) I.datum.trial
  rw [eq]
  exact tr

private theorem noEnd (ρ : Fin 3 → M) (test : Test ρ) (bad : ¬ sat ρ I.datum.truth)
    (t m : M) : ¬ sat (ext (num 0) (ext m (ext t ρ))) H6.block.selected := by
  intro yes
  have len := selectedLength _ _ (namesAtCount test t m) yes
  have zero : t = num 0 := nilLength len
  subst t
  obtain ⟨b,c,inst,tag,hc⟩ := selectedReads SUPPLY.Output.closedMatrixReads
    (namesAtCount test (num 0) m) numericalNil yes
  exact bad (SUPPLY.Numeric.instancePayload ρ (num 0) m b c inst tag
    ((I.Translate.PrefixPA.zero c (num 0)).mpr hc))

private theorem noNext (ρ : Fin 3 → M) (test : Test ρ) (bad : ¬ sat ρ I.datum.truth)
    (i r z u t m : M) : noChild H6.block (frame ρ i r z u t m) := by
  intro k _ v h
  let σ := frame ρ i r z u t m
  let η := ext v (ext (num 0) (ext k σ))
  have parts := (sat_and ..).mp ((sat_and ..).mp h).1
  obtain ⟨x,hx⟩ := (sat_ex ..).mp parts.1
  have digit := (sat_and ..).mp hx
  have eq : v = pair x (num 0) := digit.1
  have child := parts.2
  rw [Chase.childAt,sat_sub,Block.body,sat_sub] at child
  have a : (fun j => val (fun s => val η ((Sub.shift 10).up s))
      (Block.fields.up.up j)) = ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [a] at child
  have dom := digit.2
  rw [Block.domain,sat_sub] at dom
  have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
      ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [b] at dom
  have trial := namesAtCount test t m
  obtain ⟨n,hx⟩ := H6.Binders.numeralOf
    (numberReads (ext m (ext t ρ)) x v (num 0) k trial dom)
  have state := (H6.Binders.stateAt (ext m (ext t ρ)) v k).mp child
  have len : t = S k := by
    obtain ⟨_,_,d,_,_,_,l,_,evidence⟩ := state
    obtain ⟨y,hy⟩ := trial
    obtain ⟨_,bind,_,_⟩ := evidence y hy
    have hd : Drops v d (num 0) := bind.1
    rw [eq] at hd
    rw [singletonLength hd,add_succ,add_zero] at l
    exact l
  rw [eq,hx] at state
  obtain ⟨b,c,inst,tag,hc⟩ := residualReads SUPPLY.Output.closedMatrixReads
    trial (numericalNil.append n) state
  apply bad
  apply SUPPLY.Numeric.instancePayload ρ t m b c inst tag
  rw [len]
  exact (I.Translate.PrefixPA.succ k c (num 0)).mpr ⟨n,hc⟩

private theorem oneBundle (ρ : Fin 3 → M) (acc : sat ρ I.datum.accepted)
    (test : Test ρ) (bad : ¬ sat ρ I.datum.truth) :
    Bundle H6.test ρ (val ρ H6.Time.count) := by
  let i := val ρ H6.Time.count
  obtain ⟨r,tr⟩ := test
  have hf : sat (ext r (ext i ρ)) failed := by
    apply (sat_and ..).mpr
    refine ⟨tr,?_⟩
    change ¬ sat (ext r (ext i ρ)) I.datum.hit
    intro hit
    have q := sound (I.datum.forget (Δ := [])) ρ i r hit
    rw [sat_lift,sat_lift] at q
    exact bad q
  have here : Test ρ := ⟨r,tr⟩
  obtain ⟨z,B,p,q,t,m,tag,_,_,neg,allJ⟩ := arithmeticGroups ρ acc i r hf
  obtain ⟨w,entries⟩ := blankPath (S t)
  let u := aux B p q w
  have field : Gets u (num 3) w := fieldThree B p q w
  have no := noStamp ρ r i z t m u B p q ⟨pair w (num 0),rfl⟩ neg
  have compat := compatible H6.block rfl (frame ρ i r z u t m) w field entries
    (noNext ρ here bad i r z u t m) (fun h =>
      noEnd ρ here bad t m ((signAtEnd H6.block ρ i r z u t m (num 0)).mp h)) no
  refine ⟨r,u,z,hf,?_⟩
  intro j _
  have h : sat (env ρ i r u z j) (groups trialGroup) := allJ (pair w (num 0)) j
  rw [groups,Group.test,sat_and,sat_and] at h
  change sat (env ρ i r u z j) (groups (linked H6.extra H6.block))
  rw [groups,Group.test,sat_and,sat_and,linked,sat_and]
  exact ⟨⟨h.1.1,blockTestAt _ ρ i r u z j t m tag compat,
    extraOfBlank ρ i r u z j w field ((entries _ _).mpr ⟨zero_lt_succ _,rfl⟩)⟩,h.2⟩

theorem hostOfTest (ρ : Fin 3 → M) (acc : sat ρ I.datum.accepted)
    (test : Test ρ) (bad : ¬ sat ρ I.datum.truth) : Host ρ :=
  ⟨acc,(sat_ex ..).mp ((coverAt H6.candidate H6.test ρ (val ρ H6.Time.count)).mpr
    (oneBundle ρ acc test bad))⟩

theorem Host.failedAtCount (ρ : Fin 3 → M) (h : Host ρ) :
    ∃ u, sat (ext u (ext (val ρ H6.Time.count) ρ)) failed := by
  obtain ⟨u,hf⟩ := h.2
  exact ⟨u,((sat_and ..).mp hf).1⟩

theorem Host.small (ρ : Fin 3 → M) (h : Host ρ) (z : M)
    (size : le z (val ρ H6.Time.count)) : ¬ sat (ext z ρ) I.datum.payload := by
  intro payload
  obtain ⟨t,m,tag,tail,_⟩ := (SUPPLY.Numeric.payloadAt ρ z).mp payload
  obtain ⟨u,hf⟩ := Host.failedAtCount ρ h
  let i := val ρ H6.Time.count
  have bound := SUPPLY.Numeric.witnessBoundAt ρ u i z t m hf tag tail size
  have miss : ¬ sat (ext u (ext i ρ)) I.datum.hit := ((sat_and ..).mp hf).2
  apply miss
  rw [Triple.hit,sat_ex]
  exact ⟨z,(sat_and ..).mpr ⟨bound,(I.sat_skip (ext i ρ) u z (skip I.datum.payload)).mpr
    ((I.sat_skip ρ i z I.datum.payload).mpr payload)⟩⟩

#print axioms hostOfTest
#print axioms Host.small
end LTF.TOP3.High

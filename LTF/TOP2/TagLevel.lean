import LTF.TOP2.LanguageGuardCut
import LTF.TOP2.LanguageIntersections
import LTF.H6.Names

/-!
# An unbounded primitive row at every arithmetic level

The payload tag two is disjoint from the history and intersection
tags. A native label at index j enters levels strictly above j.
A composite can enter using one old primitive anchor selected by
its bit mask. This test inspects the anchor's tag only. It has no
recursive call and places no bound on the labels in a level.
-/
namespace LTF.TOP2.TagLevel
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first positive positive_spec positive_unique not_numeric numeric numeric_spec)
open LTF.G.UnitPA.Coded (data truthTag path)
open LTF.TOP2.Extension (slots arrival)
open LTF.L1.Rows (un atUn env)
open LTF.H6.Names.Code (digit sat_digit)
open LTF.D.Internal.Supply (trial5)

variable {M : Type} [Ops M] {n : Nat}

def Native (k z : M) :=
  ∀ m tail j, z = pair (pair m tail) (pair (num 2) j) → lt j k

def Active (P : M → Prop) (z : M) :=
  ∃ m tail b r u, z = Intersections.code m tail b r ∧ bit b u ∧ P u

def Level (P : M → Prop) (k z : M) :=
  (¬ Active P z ∧ Native k z) ∨
    ∃ m tail b r u, z = Intersections.code m tail b r ∧ bit b u ∧ P u ∧ Native k u

private def nativeF (k z : Term n) : Form n :=
  .all (.all (.all (.imp
    (.eq z.lift.lift.lift (G.UnitPA.pack (G.UnitPA.pack (.var 2) (.var 1))
      (G.UnitPA.pack (.num 2) (.var 0))))
    (.lt (.var 0) k.lift.lift.lift))))

private theorem atNative (σ : Fin n → M) (k z : Term n) :
    sat σ (nativeF k z) ↔ Native (val σ k) (val σ z) := by
  simp only [nativeF,sat,val_lift] <;> rfl

/-- The old predicate reads neither alternative data nor qualification. -/
private def baseOld : Form 9 :=
  (data (.eq (.var 0) (.var 0)) (.eq (.var 0) (.var 0))).old

/-- Under five binders the old candidate is slot nine. The selected
anchor is slot zero and the payload bound is slot five. -/
private def choice (C : Form 21) : Form 16 :=
  .ex (.ex (.ex (.ex (.ex (.and
    (.eq (.var 9) (G.UnitPA.pack (G.UnitPA.pack (.var 4) (.var 3))
      (G.UnitPA.pack (.num 1) (G.UnitPA.pack (.var 2) (.var 1)))))
    (.and (digit (.var 2) (.var 0)) (.and (un 13 baseOld 0) C)))))))

private theorem atChoice (σ : Fin 16 → M) (C : Form 21) :
    sat σ (choice C) ↔
      ∃ m tail b r u, σ 4 = Intersections.code m tail b r ∧ bit b u ∧
        sat (ext u (env 8 σ)) baseOld ∧ sat (ext u (ext r (ext b (ext tail (ext m σ))))) C := by
  simp only [choice,sat_ex,sat_and,sat_digit,atUn 13] <;> rfl

private def levelF : Form 16 :=
  .imp (.neg (.and (.neg (choice (.eq (.var 0) (.var 0)))) (nativeF (.var 0) (.var 4))))
    (choice (nativeF (.var 5) (.var 0)))

private theorem atLevel (σ : Fin 16 → M) :
    sat σ levelF ↔ Level (fun u => sat (ext u (env 8 σ)) baseOld) (σ 0) (σ 4) := by
  have active : sat σ (choice (.eq (.var 0) (.var 0))) ↔
      Active (fun u => sat (ext u (env 8 σ)) baseOld) (σ 4) := by
    rw [atChoice]
    constructor
    · rintro ⟨m,t,b,r,u,e,i,h,_⟩
      exact ⟨m,t,b,r,u,e,i,h⟩
    · rintro ⟨m,t,b,r,u,e,i,h⟩
      exact ⟨m,t,b,r,u,e,i,h,rfl⟩
  rw [levelF,sat,sat,← Classical.or_iff_not_imp_left,sat_and]
  refine or_congr (and_congr (not_congr active) (atNative σ (.var 0) (.var 4))) ?_
  simp only [atChoice,atNative] <;> rfl

def reader : Form 13 :=
  .ex (.ex (.ex (.and
    (.eq (.var 7) (G.UnitPA.pack (G.UnitPA.pack (.var 2) (.var 1))
      (G.UnitPA.pack (.num 2) (.var 0)))) levelF)))

theorem readerAt (f : Form 10) (ρ : Fin 8 → M) (t x a i z : M) :
    sat (slots ρ t x a i z) reader ↔
      ∃ m tail j, z = pair (pair m tail) (pair (num 2) j) ∧
        Level (TagCut.prior f reader ρ) j x := by
  simp only [reader,sat_ex,sat_and,atLevel] <;> rfl

def named (p k : M) :=
  pair (pair p (TagFresh.tail (num 0))) (pair (num 2) k)

variable [IsPA M]

theorem off (p k m tail b r : M) : named p k ≠ Intersections.code m tail b r := by
  intro h
  have e : (num 2 : M) = num 1 := (pair_inj (pair_inj h).2).1
  exact (by decide : (2 : Nat) ≠ 1) (num_inj.mp e)

theorem native (p k : M) : Native (S k) (named p k) := by
  intro m tail j h
  have e : k = j := (pair_inj (pair_inj h).2).2
  rw [← e]
  exact lt_succ_self _

theorem namedLevel (P : M → Prop) (p k : M) : Level P (S k) (named p k) := by
  refine .inl ⟨?_,native p k⟩
  rintro ⟨m,t,b,r,_,e,_⟩
  exact off p k m t b r e

variable (f : Form 10) (ρ : Fin 8 → M)

theorem old (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p) (k : M) :
    TagCut.prior f reader ρ (named p k) := by
  let c : Fin 7 → M := ext p (fun _ => num 0)
  exact (TagFresh.oldAt f reader ρ p hp c (pair (num 2) k)).mpr pos

/-- The raw guard contributes exactly the old domain. All old labels
are read at this single destination, including those above the code. -/
theorem read (p : M) (hp : sat (ext p ρ) (first path)) (k x : M) :
    GuardCut.edge f reader ρ x (named p k) ↔
      TagCut.prior f reader ρ x ∧ Level (TagCut.prior f reader ρ) k x := by
  let d := data f reader
  let z := named p k
  let tail := TagFresh.tail (num 0 : M)
  have mark := (positive_spec ρ p z).mpr ⟨tail,pair (num 2) k,rfl⟩
  have no := GuardCut.payload ρ (pair p tail) (num 2) k zero_lt_two
  let t := arrival ρ x z
  let a := val ρ G.UnitPA.Data.zero
  let i := val ρ G.UnitPA.Coded.start
  have seen := Extension.sat_reading reader ρ t x a i z
  have actual := readerAt f ρ t x a i z
  change sat (ext x (ext z ρ)) (Guard.guarded f reader).edge ↔ _
  rw [Guard.alternative f reader ρ x z no,Extension.edgeAt]
  constructor
  · intro hit
    obtain ⟨range,go⟩ := hit (not_numeric ρ p x z mark)
    obtain ⟨m,hm,hx⟩ := (d.range_spec ρ x z).mp range
    have e := positive_unique ρ p m z mark hm
    subst m
    obtain ⟨_,_,j,same,level⟩ := actual.mp ((seen.mp go).2 no)
    have eq : k = j := (pair_inj (pair_inj same).2).2
    exact ⟨(d.old_spec ρ x).mpr ⟨p,hp,hx⟩,eq.symm ▸ level⟩
  · rintro ⟨inside,level⟩ _
    obtain ⟨m,hm,hx⟩ := (d.old_spec ρ x).mp inside
    have e := G.UnitPA.unique_first path ρ p m hp hm
    subst m
    exact ⟨(d.range_spec ρ x z).mpr ⟨p,mark,hx⟩,
      seen.mpr ⟨fun h => (no h).elim,fun _ => actual.mpr ⟨p,tail,k,rfl,level⟩⟩⟩

/-- At an old parent the record check prevents truth visits.
The primitive reader then has just its numeric and level cases. -/
theorem classify (tr : sat ρ trial5.lift.lift.lift) (x y k : M)
    (hy : TagCut.prior f reader ρ y) (nk : Native k y) (hit : GuardCut.edge f reader ρ x y) :
    (∃ v, x = pair (num 0) v) ∨ ∃ j, lt j k ∧ Level (TagCut.prior f reader ρ) j x := by
  by_cases numEdge : sat (ext x (ext y ρ)) numeric
  · obtain ⟨v,_,e,_⟩ := (numeric_spec ρ x y).mp numEdge
    exact .inl ⟨v,e⟩
  have offTag : ¬ sat (ext y ρ) truthTag :=
    fun tag => numEdge ((GuardCut.oldTruth f reader ρ tr x y hy tag).mp hit)
  have raw := (Guard.alternative f reader ρ x y offTag).mp hit
  have go := ((Extension.edgeAt f reader ρ x y).mp raw numEdge).2
  let t := arrival ρ x y
  let a := val ρ G.UnitPA.Data.zero
  let i := val ρ G.UnitPA.Coded.start
  have ok := ((Extension.sat_reading reader ρ t x a i y).mp go).2 offTag
  obtain ⟨m,tail,j,e,level⟩ := (readerAt f ρ t x a i y).mp ok
  exact .inr ⟨j,nk m tail j e,level⟩

#print axioms readerAt
#print axioms off
#print axioms native
#print axioms namedLevel
#print axioms old
#print axioms read
#print axioms classify
end LTF.TOP2.TagLevel

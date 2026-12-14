import LTF.TOP3.TrialBand
import LTF.G.RestrictionRow

/-!
The indexed cut is the original cellBelow on the marker at that
index. This includes the numeric labels. A payload on the actual
seven-coordinate band belongs to the next cut and misses its own.
-/
namespace LTF.TOP3.Trial
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Act Digit)
open LTF.G.UnitPA.Coded (path cellBelow index tests sat_read)
variable {R : Type} [Ops R] {n : Nat} {ρ : Fin 8 → R}

def Cell (p y : R) :=
  ∃ c w, y = pair c w ∧ (c ≠ num 0 → ∃ z, Gets c (num 6) z ∧ lt z p)

namespace Chain
variable (p : Chain ρ)

def cut (i y : R) := ∃ z, Digit p.s (p.d 0) i z ∧ Cell z y

variable [IsPA R]

theorem cellAt (σ : Fin n → R) (u v : Term n) :
    sat σ (cellBelow v u) ↔ Cell (val σ u) (val σ v) := by
  simp only [cellBelow, sat_ex, sat_and, sat, sat_read, val_lift]
  rfl

theorem cellDef : Definable₂ (@Cell R _) := by
  refine ⟨[],fun σ _ => ⟨cellBelow (.var 1) (.var 0),fun e => ?_⟩⟩
  exact cellAt _ _ _

theorem cutDef : Definable₂ p.cut := by
  unfold Definable₂ cut
  apply dp_ex
  apply dp_and
  · unfold Digit; definable
  · exact app₂ cellDef (dt_var _) (dt_var _)

variable {j : R}

theorem atIndex (i : Fin 7) (h : le j (S (ρ 4))) :
    ∃ x, Digit p.s (p.d i) j x := by
  obtain ⟨_,e⟩ := p.endAt i
  exact (p.steps i).read e h

noncomputable def point (j : R) (i : Fin 7) : R :=
  open Classical in
  if h : le j (S (ρ 4)) then Classical.choose (p.atIndex i h) else num 0

theorem digit (i : Fin 7) (h : le j (S (ρ 4))) :
    Digit p.s (p.d i) j (p.point j i) := by
  rw [point,dif_pos h]
  exact Classical.choose_spec (p.atIndex i h)

theorem shift (i : Fin 7) (h : lt j (S (ρ 4))) :
    Act p.s p.t p.a (p.point j i) (p.point (S j) i) := by
  obtain ⟨u,v,x,y,m⟩ := p.steps i j h
  rwa [x.unique (p.digit i (le_of_lt h)),y.unique (p.digit i (succ_le_of_lt h))] at m

theorem across (i : Fin 7) (h : lt j (S (ρ 4))) :
    lt (p.point j i) (p.point (S j) 0) := by
  let P (k : R) := lt k (S (ρ 4)) → ∀ x y,
    Digit p.s (p.d i) k x → Digit p.s (p.d 0) (S k) y → lt x y
  have dp : Definable P := by unfold P Digit; definable
  suffices m : P j from m h _ _ (p.digit i (le_of_lt h)) (p.digit 0 (succ_le_of_lt h))
  apply induction_on j dp
  · intro b x y e d
    obtain ⟨u,v,l,r,m⟩ := p.steps 0 _ b
    obtain ⟨w,first,gap⟩ := p.jumps
    rw [l.unique (p.start 0)] at m
    rw [e.unique (p.start i),d.unique r,uniqueAct m first]
    exact lt_of_le_of_lt (p.bound i) gap
  · intro k ih b x y e d
    have b' := lt_trans (lt_succ_self k) b
    obtain ⟨u,v,l,r,m⟩ := p.steps i _ b'
    obtain ⟨a,w,f,g,n⟩ := p.steps 0 _ b
    rw [e.unique r,d.unique g]
    exact strictAct p.track.table p.track.small (ih b' _ _ l f) m n

theorem belowTop (h : le j (S (ρ 4))) :
    lt (p.point j 0) (p.point j 6) := by
  let P (k : R) := le k (S (ρ 4)) → ∀ x y,
    Digit p.s (p.d 0) k x → Digit p.s (p.d 6) k y → lt x y
  have dp : Definable P := by unfold P le Digit; definable
  suffices m : P j from m h _ _ (p.digit 0 h) (p.digit 6 h)
  apply induction_on j dp
  · intro _ x y e d
    rw [e.unique (p.start 0),d.unique (p.start 6)]
    exact p.gap
  · intro k ih b x y e d
    have b' := lt_of_lt_of_le (lt_succ_self k) b
    obtain ⟨u,v,l,r,m⟩ := p.steps 0 _ b'
    obtain ⟨a,w,f,g,n⟩ := p.steps 6 _ b'
    rw [e.unique r,d.unique g]
    exact strictAct p.track.table p.track.small (ih (le_of_lt b') _ _ l f) m n

theorem cutAt (h : le j (S (ρ 4))) (y : R) : p.cut j y ↔ Cell (p.point j 0) y := by
  constructor
  · rintro ⟨z,hz,a⟩
    rwa [hz.unique (p.digit 0 h)] at a
  · exact fun a => ⟨_,p.digit 0 h,a⟩

theorem rise (h : lt j (S (ρ 4))) (y : R) (a : p.cut j y) : p.cut (S j) y := by
  obtain ⟨c,w,e,f⟩ := (p.cutAt (le_of_lt h) y).mp a
  refine (p.cutAt (succ_le_of_lt h) y).mpr ⟨c,w,e,fun nz => ?_⟩
  obtain ⟨z,d,b⟩ := f nz
  exact ⟨z,d,lt_trans b (p.across 0 h)⟩

noncomputable def label (j w : R) := pair (pack (p.point j)) w

theorem bandAt {k : R} (j w : R) (h : le k (S (ρ 4))) :
    p.cut k (p.label j w) ↔ lt (p.point j 6) (p.point k 0) := by
  rw [p.cutAt h]
  let σ := ext (p.label j w) (ext (p.point k 0) Fin.elim0)
  exact (cellAt σ (.var 1) (.var 0)).symm.trans
    (G.UnitPA.Coded.positive_below σ (.var 0) (.var 1) (p.point j) w rfl)

theorem fresh (h : lt j (S (ρ 4))) (w : R) :
    p.cut (S j) (p.label j w) ∧ ¬ p.cut j (p.label j w) :=
  ⟨(p.bandAt j w (succ_le_of_lt h)).mpr (p.across 6 h),
   fun bad => lt_asymm (p.belowTop (le_of_lt h)) ((p.bandAt j w (le_of_lt h)).mp bad)⟩

theorem pathAt (i : Fin 7) (h : le j (S (ρ 4))) :
    Path p.s p.t p.a (p.c i) j (p.point j i) :=
  ⟨_,p.start i,p.digit i h,(p.steps i).truncate h⟩

omit [IsPA R] in
private theorem testCons (σ : Fin n → R) (u : Form n) (us : List (Form n)) :
    sat σ (tests (u :: us)) ↔ sat σ u ∧ sat σ (tests us) :=
  sat_and σ u (tests us)

def oldIndex (ρ : Fin 8 → R) := add (ρ 0) (num 2)

def fields : Fin 8 → R := ext p.s (ext p.H (ext p.t (ext p.B (ext p.a
  (ext p.X (ext (pack p.c) (ext p.right Fin.elim0)))))))

theorem get (i : Fin 8) : Gets (ρ 3) (num i.val) (p.fields i) := by
  rw [p.source]
  exact gets_pack p.fields i

theorem pathExact (h : le (oldIndex ρ) (S (ρ 4))) (y : R) :
    sat (ext y ρ) path ↔ y = p.point (oldIndex ρ) 0 := by
  simp only [path, D.Internal.Supply.hide, sat_ex, testCons, sat_read, orbitAt]
  constructor
  · rintro ⟨s,t,a,c,x,hs,ht,ha,hc,hx,orb,_⟩
    have es : s = p.s := gets_unique hs (p.get 0)
    have et : t = p.t := gets_unique ht (p.get 2)
    have ea : a = p.a := gets_unique ha (p.get 4)
    have ec : c = pack p.c := gets_unique hc (p.get 6)
    subst s t a c
    have ex : x = p.c 0 := gets_unique hx (gets_pack p.c 0)
    subst x
    exact Path.unique orb (p.pathAt 0 h)
  · rintro rfl
    exact ⟨p.s,p.t,p.a,pack p.c,p.c 0,p.get 0,p.get 2,p.get 4,p.get 6,
      gets_pack p.c 0,p.pathAt 0 h,Eq.refl _⟩

theorem chosen (h : le (oldIndex ρ) (S (ρ 4))) :
    sat (ext (p.point (oldIndex ρ) 0) ρ) (G.UnitPA.first path) :=
  (G.UnitPA.first_spec ..).mpr ⟨(p.pathExact h _).mpr rfl,fun y low hy =>
    lt_irrefl (p.point (oldIndex ρ) 0) (by rwa [(p.pathExact h y).mp hy] at low)⟩

theorem oldAt (h : le (oldIndex ρ) (S (ρ 4))) (y : R) :
    sat (ext y ρ) G.Restriction.original.old ↔ p.cut (oldIndex ρ) y := by
  rw [G.Restriction.original.old_spec,p.cutAt h]
  constructor
  · rintro ⟨z,hz,b⟩
    have e := (p.pathExact h z).mp ((G.UnitPA.first_spec ..).mp hz).1
    subst z
    exact (cellAt _ _ _).mp b
  · exact fun a => ⟨_,p.chosen h,(cellAt _ _ _).mpr a⟩

theorem recordCut {Z : R} (hz : sat (ext Z ρ) E.Coded.restriction.record)
    (h : le (oldIndex ρ) (S (ρ 4))) (y : R) :
    sat (ext y (ext Z ρ)) G.Restriction.cutZ ↔ p.cut (oldIndex ρ) y :=
  (G.Restriction.cut_iff ρ Z y hz).trans (p.oldAt h y)

#print axioms recordCut
#print axioms fresh
end Chain
end LTF.TOP3.Trial

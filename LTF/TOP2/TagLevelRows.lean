import LTF.TOP2.TagLevel
import LTF.TOP2.LanguageProbes

/-!
# Old rows on the guarded level reader

The primitive levels cover every old name and are closed under
predecessors. At each level, finite probes select doubletons.
The construction remembers the primitive parent as a bit, so the
resulting label belongs to the next level. Two such steps give a
single bound on all ordered pairs from a row.

No bound on the numerical codes of the members of a level is used.
-/
namespace LTF.TOP2.TagLevel
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path data)
open LTF.E.Coded.PAQuery (openTrial8 descriptor input)
open LTF.TOP2.Intersections (code combine)

variable {M : Type} [Ops M]

abbrev Point (f : Form 10) (ρ : Fin 8 → M) :=
  TagTest.Tag (TagCut.prior f reader ρ)

def relation (f P : Form 10) (ρ : Fin 8 → M) : Point f ρ → Point f ρ → Prop :=
  TagTest.rel (TagCut.prior f reader ρ)
    (GuardCut.edge f (combine f reader (Probes.test f reader P)) ρ)

variable [IsPA M]

theorem mono {U : M → Prop} {j k x : M} (h : le j k) (low : Level U j x) :
    Level U k x := by
  rcases low with ⟨off',small⟩ | ⟨m,t,b,r,u,eq,hit,old',small⟩
  · exact .inl ⟨off',fun i s n e => lt_of_lt_of_le (small i s n e) h⟩
  · exact .inr ⟨m,t,b,r,u,eq,hit,old',fun i s n e => lt_of_lt_of_le (small i s n e) h⟩

private theorem nativeSelf (x : M) : Native x x := by
  intro m t j h
  rw [h]
  exact lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)

/-- A primitive level is a proper component of its name. A level
carried by an anchor is smaller than the mask containing the anchor. -/
theorem atSelf (U : M → Prop) (x : M) : Level U x x := by
  by_cases act : Active U x
  · obtain ⟨m,t,b,r,u,h,hit,hu⟩ := act
    have bx : lt b x := by
      rw [h]
      exact lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
    have ux := lt_trans (Inst.bit_lt hit) bx
    exact .inr ⟨m,t,b,r,u,h,hit,hu,fun i s j e => lt_trans (nativeSelf u i s j e) ux⟩
  · exact .inl ⟨act,nativeSelf x⟩

theorem number (U : M → Prop) (k v : M) : Level U k (pair (num 0) v) := by
  have no (m t w : M) (e : pair (num 0) v = pair (pair m t) w) : False := by
    have bound := pair_pos m t
    rw [← (pair_inj e).1] at bound
    exact lt_irrefl _ bound
  apply Or.inl
  constructor
  · rintro ⟨m,t,b,r,_,e,_⟩
    exact no m t _ e
  · exact fun m t j e => (no m t _ e).elim

/-- On active rows, use exactly the anchor named in the level test.
Every selected primitive row bounds the whole intersection. -/
theorem descend (f : Form 10) (T : Form 11) (ρ : Fin 8 → M)
    (tr : sat ρ trial5.lift.lift.lift) {x y k : M} (hy : TagCut.prior f reader ρ y)
    (low : Level (TagCut.prior f reader ρ) k y)
    (e : GuardCut.edge f (combine f reader T) ρ x y) :
    (∃ v, x = pair (num 0) v) ∨ ∃ j, lt j k ∧ Level (TagCut.prior f reader ρ) j x := by
  rcases low with ⟨no,small⟩ | ⟨m,t,b,r,u,rfl,hit,hu,small⟩
  · have inactive : ¬ Intersections.active f reader ρ y := by
      rintro ⟨_,i,s,c,a,eq,v,g,h⟩
      exact no ⟨i,s,c,a,v,eq,g,h⟩
    exact classify f ρ tr x y k hy small ((Intersections.originalOfNotActive f reader T ρ x y hy inactive).mp e)
  · have inside := (GuardCut.old f (combine f reader T) T ρ x (code m t b r) hy).mpr e
    have bits := ((Intersections.composite f reader T ρ x m t b r hy ⟨u,hit,hu⟩).mp inside).2.1
    exact classify f ρ tr x u k hu small ((GuardCut.old f reader T ρ x u hu).mp (bits u hit))

theorem down (f : Form 10) (T : Form 11) (ρ : Fin 8 → M)
    (tr : sat ρ trial5.lift.lift.lift) {x y k : M} (hy : TagCut.prior f reader ρ y)
    (low : Level (TagCut.prior f reader ρ) k y)
    (e : GuardCut.edge f (combine f reader T) ρ x y) :
    Level (TagCut.prior f reader ρ) k x := by
  rcases descend f T ρ tr hy low e with ⟨v,hv⟩ | ⟨j,hj,mem⟩
  · rw [hv]
    exact number _ _ _
  · exact mono (le_of_lt hj) mem

variable (f P : Form 10) (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
  (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include hp pos in
theorem layer (k : M) : ∃ a : Point f ρ, ∀ x : Point f ρ,
    relation f P ρ x a ↔ Level (TagCut.prior f reader ρ) k x.val := by
  have ha := old f ρ p hp pos k
  refine ⟨⟨named p k,ha⟩,fun x => ?_⟩
  exact (Intersections.original f reader (Probes.test f reader P) ρ x.val
    (named p k) ha (off p k)).trans
      ((read f ρ p hp k x.val).trans ⟨And.right,fun h => ⟨x.property,h⟩⟩)

include tr hp pos in
theorem selectRow (k : M) {F : M → Prop} (dF : Definable F) (d : M)
    (locality : ∀ x y, LabelProfiles.Same (Probes.probe f reader P) ρ d x y → F x → F y) :
    ∃ z : Point f ρ, Level (TagCut.prior f reader ρ) (S k) z.val ∧
      ∀ x : Point f ρ, relation f P ρ x z ↔
        Level (TagCut.prior f reader ρ) k x.val ∧ F x.val := by
  let T := Probes.test f reader P
  have dOld : Definable (TagCut.prior f reader ρ) :=
    I.Translate.PAInd.definableAt ρ (data f reader).old
  obtain ⟨q,hq⟩ := LabelProfiles.encode (Probes.probe f reader P) ρ dOld dF d
    (fun x y _ _ => locality x y)
  obtain ⟨σ,_,trial,_⟩ := openTrial8 ρ tr
  let w := pair (pair p (TagFresh.tail p)) (pair (descriptor (input σ)) q)
  let a := named p k
  have ha := old f ρ p hp pos k
  obtain ⟨m,b,r,hz,keep,row⟩ := Intersections.below f reader T ρ p hp pos a w ha (off p k)
  let t := TagFresh.tail (num 0 : M)
  let z := code m t b r
  refine ⟨⟨z,hz⟩,.inr ⟨m,t,b,r,a,rfl,keep,ha,native p k⟩,fun x => ?_⟩
  have out := (GuardCut.output f (combine f reader T) T ρ (u := input σ) trial p hp q).2 x.val
  refine (GuardCut.old f (combine f reader T) T ρ x.val z hz).symm.trans
    ((row x.val).trans (and_congr ?_ ?_))
  · refine (GuardCut.old f (combine f reader T) T ρ x.val a ha).trans ?_
    refine (Intersections.original f reader T ρ x.val a ha (off p k)).trans ?_
    exact (read f ρ p hp k x.val).trans ⟨And.right,fun h => ⟨x.property,h⟩⟩
  · exact out.trans (Iff.trans ⟨And.right,fun h => ⟨x.property,h⟩⟩ (hq x.val x.property))

include tr hp pos in
/-- Within one level, the two requested labels are individually
recognized by the equality probes. -/
theorem double (k : M) (x y : Point f ρ)
    (hx : Level (TagCut.prior f reader ρ) k x.val)
    (hy : Level (TagCut.prior f reader ρ) k y.val) :
    ∃ z : Point f ρ, Level (TagCut.prior f reader ρ) (S k) z.val ∧
      G.Double (relation f P ρ) x y z := by
  let F := fun u => u = x.val ∨ u = y.val
  have dF : Definable F := by
    unfold F
    definable
  let d := add (S x.val) (S y.val)
  have small (u : M) (hit : F u) : lt u d := by
    rcases hit with rfl | rfl
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_right _ _)
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)
  have loc (u v : M) (h : LabelProfiles.Same (Probes.probe f reader P) ρ (Probes.bound d) u v)
      (e : F u) : F v := by
    have eq := Probes.unique f reader P ρ d u v (small u e) h
    exact eq ▸ e
  obtain ⟨z,hz,row⟩ := selectRow f P ρ tr p hp pos k dF (Probes.bound d) loc
  refine ⟨z,hz,fun u => (row u).trans ?_⟩
  constructor
  · rintro ⟨_,e|e⟩
    · exact .inl (Subtype.ext e)
    · exact .inr (Subtype.ext e)
  · rintro (rfl|rfl)
    · exact ⟨hx,.inl rfl⟩
    · exact ⟨hy,.inr rfl⟩

include tr hp pos in
theorem unionRow (a b : Point f ρ) :
    G.Row (relation f P ρ) (fun x => relation f P ρ x a ∨ relation f P ρ x b) := by
  let T := Probes.test f reader P
  let r := GuardCut.edge f (combine f reader T) ρ
  let F := fun u => r u a.val ∨ r u b.val
  have dr : Definable₂ r := LabelProfiles.binary (Guard.guarded f (combine f reader T)).edge ρ
  have dF : Definable F :=
    dp_or (app₂ dr (dt_var (n := 1) 0) (dt_const a.val))
      (app₂ dr (dt_var (n := 1) 0) (dt_const b.val))
  obtain ⟨i,hA⟩ := Probes.support f reader P ρ tr a.val a.property
  obtain ⟨j,hB⟩ := Probes.support f reader P ρ tr b.val b.property
  have loc (x y : M) (h : LabelProfiles.Same (Probes.probe f reader P) ρ (add i j) x y)
      (e : F x) : F y := by
    rcases e with e|e
    · exact .inl ((hA x y (fun u l => h u (lt_of_lt_of_le l (le_add_right _ _)))).mp e)
    · exact .inr ((hB x y (fun u l => h u (lt_of_lt_of_le l (le_add_left _ _)))).mp e)
  let k := add a.val b.val
  obtain ⟨z,_,row⟩ := selectRow f P ρ tr p hp pos k dF (add i j) loc
  refine ⟨z,fun x => (row x).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  rcases h with h|h
  · exact down f T ρ tr a.property
      (mono (le_add_right _ _) (atSelf _ a.val)) h
  · exact down f T ρ tr b.property
      (mono (le_add_left _ _) (atSelf _ b.val)) h

include tr hp pos in
theorem rows : G.Rows (relation f P ρ) := by
  let T := Probes.test f reader P
  refine ⟨?_,unionRow f P ρ tr p hp pos,?_,?_⟩
  · intro x y
    have hx := mono (le_add_right x.val y.val) (atSelf (TagCut.prior f reader ρ) x.val)
    have hy := mono (le_add_left x.val y.val) (atSelf (TagCut.prior f reader ρ) y.val)
    obtain ⟨z,_,h⟩ := double f P ρ tr p hp pos (add x.val y.val) x y hx hy
    exact ⟨z,h⟩
  · intro x
    obtain ⟨a,row⟩ := layer f P ρ p hp pos x.val
    refine ⟨a,(row x).mpr (atSelf _ _),?_⟩
    intro y hy z e
    exact (row z).mpr (down f T ρ tr (x := z.val) y.property ((row y).mp hy) e)
  · intro t
    obtain ⟨a,row⟩ := layer f P ρ p hp pos (S (S t.val))
    refine ⟨a,?_⟩
    intro x y hx hy
    have lx := down f T ρ tr (x := x.val) t.property (atSelf _ t.val) hx
    have ly := down f T ρ tr (x := y.val) t.property (atSelf _ t.val) hy
    obtain ⟨u,lu,hu⟩ := double f P ρ tr p hp pos t.val x x lx lx
    obtain ⟨v,lv,hv⟩ := double f P ρ tr p hp pos t.val x y lx ly
    obtain ⟨w,lw,hw⟩ := double f P ρ tr p hp pos (S t.val) u v lu lv
    exact ⟨w,(row w).mpr lw,u,v,hu,hv,hw⟩

include tr hp pos in
theorem covers (a : M) (ha : TagCut.prior f reader ρ a) :
    ∀ x, TagCut.prior f reader ρ x →
      GuardCut.edge f (combine f reader (Probes.test f reader P)) ρ x a →
      GuardCut.edge f (combine f reader (Probes.test f reader P)) ρ x (named p a) := by
  intro x hx e
  let T := Probes.test f reader P
  have low := down f T ρ tr (x := x) ha (atSelf _ a) e
  exact (Intersections.original f reader T ρ x (named p a)
    (old f ρ p hp pos a) (off p a)).mpr ((read f ρ p hp a x).mpr ⟨hx,low⟩)

theorem selectedRows (rd : I.Lines.Reading) (o : Form 13)
    (ctx : SatCtx ρ (rd.qualified (G.UnitPA.Coded.q f o))) :
    G.Rows (relation f P ρ) := by
  have sel : SatCtx ρ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr' := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  obtain ⟨m,hm,positive⟩ := TagRecord.marker f o ρ tr' (ctx _ (.head _))
  exact rows f P ρ tr' m hm positive

#print axioms atSelf
#print axioms descend
#print axioms down
#print axioms layer
#print axioms selectRow
#print axioms double
#print axioms unionRow
#print axioms rows
#print axioms covers
#print axioms selectedRows
end LTF.TOP2.TagLevel

import LTF.LW.Bottom

/-! A raw transitive cover at H5 would have to be an entire marker cut.
The visit test reads coordinate one of a cell, whereas membership of a
positive label in a cut reads coordinate six. Varying the marker while
retaining both of these coordinates contradicts transitivity. -/
namespace LTF.LT1
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (a q edge source cut route found)
open LTF.G.UnitPA (first unique_first positive_spec positive_unique not_numeric numeric_spec)
open LTF.G.UnitPA.Coded (positive_below visit)
open LTF.LW (Elt RecAt NumAt Below atRead readOutside writeOutside addressTag address
  visitData unary binary peel)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {x w : M}

omit [IsPA M] in
private theorem readCut (ρ : Fin 8 → M) (x w : M) :
    sat (ext x (ext w ρ)) cut ↔
      ∃ p, sat (ext p (ext w ρ)) (first route) ∧ Below ρ x p := by
  rw [cut,sat_ex]
  refine exists_congr fun p => ?_
  rw [sat_and,I.sat_skip,sat_sub]
  refine and_congr Iff.rfl ?_
  change _ ↔ sat (ext x (ext p ρ)) source.below
  rw [← source.swap_spec ρ p x]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ (source.below.sub G.UnitPA.Data.swap))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem fullRow (e : Elt ρ x w) (n : ¬ NumAt ρ x w) :
    ∃ p, ∀ y, Elt ρ y w ↔ Below ρ y p := by
  by_cases r : RecAt ρ w
  · have eq (y : M) : Elt ρ y w ↔ sat (ext y (ext w ρ)) cut ∧ sat (ext w ρ) found := by
      rw [Elt,edge,sat_and]
      have k := (sat_lift (ext w ρ) y q.record).mpr r
      constructor
      · intro g
        obtain ⟨c,h⟩ := (sat_and ..).mp (g.1 k)
        exact ⟨c,(sat_lift ..).mp h⟩
      · rintro ⟨c,h⟩
        exact ⟨fun _ => (sat_and ..).mpr ⟨c,(sat_lift ..).mpr h⟩,fun bad => (bad k).elim⟩
    obtain ⟨h,f⟩ := (eq x).mp e
    obtain ⟨p,hp,_⟩ := (readCut ..).mp h
    refine ⟨p,fun y => (eq y).trans ?_⟩
    rw [readCut]
    constructor
    · rintro ⟨⟨b,hb,below⟩,_⟩
      rw [unique_first route (ext w ρ) p b hp hb]
      exact below
    · exact fun h => ⟨⟨p,hp,h⟩,f⟩
  · obtain ⟨⟨p,pos,_⟩,vis⟩ := readOutside r n e
    obtain ⟨c,l,u,v,P,addr,got,move⟩ := visitData _ vis
    have tag := addressTag (ρ := ρ) (z := w) (c := c) (u := u) (v := v) (p := P) addr
    refine ⟨p,fun y => ⟨?_,writeOutside r tag pos (move c got _ rfl rfl addr)⟩⟩
    intro ey
    obtain ⟨⟨b,hb,below⟩,_⟩ := readOutside r (not_numeric ρ p y w pos) ey
    rw [positive_unique ρ p b w pos hb]
    exact below

private theorem avoid {c b : M} (large : lt (ρ 3) c) : ¬ RecAt ρ (pair c b) := by
  intro h
  change sat (ext (pair c b) ρ) E.Coded.record at h
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at h
  simp only [E.Coded.rawRecord,D.Internal.Supply.hide,E.Coded.Data.equations,
    sat_ex,sat_and] at h
  obtain ⟨s,H,t,B,P,X,l,v,trial,recEq⟩ := h
  have code : ρ 3 = pair s (pair H (pair t (pair B (pair P (pair X
      (pair l (pair v (num 0)))))))) := trial
  have eq : pair c b = pair s (pair H (pair t (pair B (pair X (pair (num 3)
      (pair (num 4) (pair P (pair l (pair (num 1) (pair (num 2) (num 0))))))))))) := recEq
  apply lt_asymm large
  rw [(pair_inj eq).1,code]
  exact fst_lt_pair _ _

private def sample (t : M) := pair (pack (fun _ : Fin 7 => t)) (num 0)

private theorem sampleAt (ρ : Fin 8 → M) (t p : M) :
    Below ρ (sample t) p ↔ lt t p :=
  positive_below (ext (sample t) (ext p ρ)) (.var 0) (.var 1)
    (fun _ : Fin 7 => t) (num 0) rfl

private theorem escaping (ρ : Fin 8 → M) (p : M) (hp : lt (num 0) p)
    (seen : ∃ y z, sat (atRead ρ y z) visit) :
    ∃ y, Below ρ y p ∧ Elt ρ (sample p) y := by
  obtain ⟨u,v,vis⟩ := seen
  obtain ⟨c,l,j,k,P,_,_,move⟩ := visitData (atRead ρ u v) vis
  let tail : Fin 4 → M := fun _ => num 0
  let f : Fin 7 → M := ext (S p) (ext l (ext (ρ 3) tail))
  let d := pack f
  let y := address d (ρ 3) j k P
  let b := pair (num 0) (pair (ρ 3) (pair j (pair k P)))
  have large : lt (ρ 3) d :=
    lt_trans (fst_lt_pair (ρ 3) (pack tail))
      (lt_trans (snd_lt_pair l _) (snd_lt_pair (S p) _))
  have away : ¬ RecAt ρ y := avoid (ρ := ρ) (b := b) large
  have pos : sat (ext (S p) (ext y ρ)) G.UnitPA.positive :=
    (positive_spec ρ (S p) y).mpr ⟨pair l (pair (ρ 3) (pack tail)),b,rfl⟩
  have got : Gets d (num 1) l := gets_pack f 1
  refine ⟨y,(positive_below (ext y (ext p ρ)) (.var 0) (.var 1) f b rfl).mpr hp,?_⟩
  exact writeOutside away (addressTag (c := d) (u := j) (v := k) (p := P) rfl)
    pos (move d got (atRead ρ (sample p) y) rfl rfl rfl)
    ((sampleAt ρ p (S p)).mpr (lt_succ_self p))

/-- A single tagged visit destroys every putative transitive raw cover
of the positive label whose seventh coordinate is zero. -/
theorem impossibleCover (ρ : Fin 8 → M) (cover : sat ρ (L1.Rows.cover a))
    (positive : ∃ p, sat (ext p ρ) (first source.path) ∧ lt (num 0) p)
    (visit : ∃ y z, sat (atRead ρ y z) G.UnitPA.Coded.visit) : False := by
  obtain ⟨p,hp,pos⟩ := positive
  let x : M := sample (num 0)
  have old : sat (ext x ρ) source.old :=
    (source.old_spec ρ x).mpr ⟨p,hp,(sampleAt ρ _ p).mpr pos⟩
  have im : sat (ext x ρ) (L1.Rows.old a) := by
    simp only [L1.Rows.old,sat_ex,binary 2,peel 1,peel 0]
    exact ⟨x,(source.copy_spec ρ x x).mpr ⟨old,rfl⟩⟩
  simp only [L1.Rows.cover,sat,sat_ex,sat_and,unary 1,unary 2,binary 2,
    binary 3,binary 4,peel 3,peel 2,peel 1,peel 0] at cover
  obtain ⟨w,_,e,trans⟩ := cover x im
  have n : ¬ NumAt ρ x w := by
    intro h
    obtain ⟨u,_,eq,_,_⟩ := (numeric_spec ρ x w).mp h
    have z : pair (num 0 : M) (pack (fun _ : Fin 6 => num 0)) = num 0 :=
      (pair_inj eq).1
    have g := pair_pos (num 0 : M) (pack (fun _ : Fin 6 => num 0))
    rw [z] at g
    exact lt_irrefl _ g
  obtain ⟨t,row⟩ := fullRow (ρ := ρ) (x := x) (w := w) e n
  obtain ⟨y,hy,hz⟩ := escaping ρ t ((sampleAt ρ (num 0) t).mp ((row x).mp e)) visit
  have inRow := trans y ((row y).mpr hy) (sample t) hz
  exact lt_irrefl t ((sampleAt ρ t t).mp ((row _).mp inRow))

#print axioms impossibleCover
end LTF.LT1

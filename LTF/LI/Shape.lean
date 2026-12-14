import LTF.LI.Input

/-! Classification of the raw edge. For a fixed trial an inhabited
row is either a numerical initial segment or a strict cell threshold.
At the restriction descriptor that threshold is the old marker. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a source edge route found)
open LTF.G.UnitPA (numeric positive numeric_spec positive_spec not_numeric positive_unique)
open LTF.G.UnitPA.Coded (tests sat_read number_below sat_cell positive_below)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

def B (ρ : Fin 8 → M) (x d : M) := sat (ext x (ext d ρ)) source.below
def N (x n : M) := ∃ i, x = pair (num 0) i ∧ lt i n
def Live (ρ : Fin 8 → M) := ∃ z, ¬ sat (ext z ρ) q.record ∧ activeAt ρ z

/- Reuse the descriptor projection from Endpoint.Rows. The two
projection lemmas there are private and sameRecord requires a window.
We need their formulas also when no time is permitted. -/
private theorem listTest {n : Nat} (σ : Fin n → M) (b : Form n) (bs : List (Form n)) :
    sat σ (tests (b :: bs)) ↔ sat σ b ∧ sat σ (tests bs) :=
  sat_and σ b (tests bs)

variable [IsPA M]

/-- Two lookups of one component have the same graph. -/
private theorem address {t z i j x : M} (u : Gets z i x) (v : Gets t j x) (y : M) :
    Gets z i y ↔ Gets t j y := by
  exact ⟨fun g => (gets_unique u g) ▸ v, fun g => (gets_unique v g) ▸ u⟩

private theorem pathAt (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) q.record) (b : M) :
    sat (ext b (ext z ρ)) route ↔ sat (ext b ρ) source.path := by
  change sat _ E.Coded.record at hz
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s,h,n,d,p,x,l,v,u,w⟩ := hz
  let t : Fin 8 → M := ext s (ext h (ext n (ext d (ext p (ext x (ext l (ext v Fin.elim0)))))))
  let f : Fin 11 → M := ext s (ext h (ext n (ext d (ext x (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))))
  have trial : ρ 3 = A.Model.pack t := u
  have recEq : z = A.Model.pack f := w
  have eq (i : Fin 11) (j : Fin 8) (e : f i = t j) :
      ∀ y, Gets z (num i.val) y ↔ Gets (ρ 3) (num j.val) y := by
    rw [trial,recEq]
    have g := gets_pack f i
    rw [e] at g
    exact address g (gets_pack t j)
  change _ ↔ sat (ext b ρ) G.UnitPA.Coded.path
  simp only [route, G.UnitPA.Coded.path, hide, sat_ex, listTest, sat_read]
  refine exists_congr fun S => exists_congr fun N => exists_congr fun P =>
    exists_congr fun L => exists_congr fun y => ?_
  refine and_congr (eq 0 0 rfl S) (and_congr (eq 2 2 rfl N) (and_congr
    (eq 7 4 rfl P) (and_congr (eq 8 6 rfl L) (and_congr Iff.rfl (and_congr ?_ ?_)))))
  · rw [sat_sub]
    apply Iff.of_eq
    apply congrArg (fun σ => sat σ
      (G.UnitPA.Coded.orbit (.var 4) (.var 3) (.var 2)
        (G.UnitPA.Coded.index (.var 6)) (.var 0) (.var 5) : Form 14))
    funext i
    refine Fin.cases ?_ (fun i1 => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i2 => ?_) i1
    · rfl
    refine Fin.cases ?_ (fun i3 => ?_) i2
    · rfl
    refine Fin.cases ?_ (fun i4 => ?_) i3
    · rfl
    refine Fin.cases ?_ (fun i5 => ?_) i4
    · rfl
    refine Fin.cases ?_ (fun i6 => ?_) i5 <;> rfl
  · exact iff_of_true (Eq.refl _) (Eq.refl _)

theorem cutAt (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) q.record) (y : M) :
    sat (ext y (ext z ρ)) Endpoint.cut ↔ sat (ext y ρ) source.old := by
  rw [Endpoint.cut, sat_ex, source.old_spec]
  refine exists_congr fun b => ?_
  rw [sat_and, I.sat_skip, G.UnitPA.first_spec, G.UnitPA.first_spec]
  refine and_congr (and_congr (pathAt ρ z hz b) ?_) ?_
  · constructor
    · exact fun u t ht g => u t ht ((pathAt ρ z hz t).mpr g)
    · exact fun u t ht g => u t ht ((pathAt ρ z hz t).mp g)
  · rw [← source.swap_spec ρ b y, sat_sub]
    apply Iff.of_eq
    apply congrArg (fun σ => sat σ (source.below.sub G.UnitPA.Data.swap))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem oldMarker (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (G.UnitPA.first source.path))
    (x : M) : O ρ x ↔ B ρ x p := by
  rw [O,source.old_spec]
  constructor
  · rintro ⟨d,hd,h⟩
    obtain rfl := G.UnitPA.unique_first source.path ρ p d hp hd
    exact h
  · exact fun h => ⟨p,hp,h⟩

theorem mono (ρ : Fin 8 → M) (x d p : M) (h : le d p) (y : B ρ x d) : B ρ x p := by
  have existsPair : ∃ c v, x = pair c v := by
    change sat (ext x (ext d ρ)) (G.UnitPA.Coded.cellBelow (.var 0) (.var 1)) at y
    simp only [G.UnitPA.Coded.cellBelow,sat_ex,sat_and] at y
    obtain ⟨c,v,e,_⟩ := y
    exact ⟨c,v,e⟩
  obtain ⟨c,v,e⟩ := existsPair
  have b (k : M) : B ρ x k ↔ (c ≠ num 0 → ∃ t, Gets c (num 6) t ∧ lt t k) :=
    sat_cell (ext x (ext k ρ)) (.var 0) (.var 1) c v e
  apply (b p).mpr
  intro nz
  obtain ⟨t,digit,small⟩ := (b d).mp y nz
  exact ⟨t,digit,lt_of_lt_of_le small h⟩

theorem positiveThreshold (ρ : Fin 8 → M) {x p c v : M} (b : B ρ x p)
    (e : x = pair c v) (nz : c ≠ num 0) : lt (num 0) p := by
  obtain ⟨t,_,h⟩ := (sat_cell (ext x (ext p ρ)) (.var 0) (.var 1) c v e).mp b nz
  exact lt_of_le_of_lt (zero_le t) h

omit [IsPA M] in
theorem outsideAt (ρ : Fin 8 → M) (z : M) (no : ¬ sat (ext z ρ) q.record) (x : M) :
    E ρ x z ↔ sat (ext x (ext z ρ)) numeric ∨
      (sat (ext x (ext z ρ)) source.range ∧ activeAt ρ z) := by
  have step : E ρ x z ↔ sat (ext x (ext z ρ)) source.edge := by
    simp only [E,edge,sat_and,sat,sat_lift]
    exact ⟨fun h => h.2 no,fun h => ⟨fun r => (no r).elim,fun _ => h⟩⟩
  rw [step,G.UnitPA.Data.edge,sat,sat,source.apply_args]
  have read : sat (input ρ z x) source.query.read ↔
      sat (ext x (ext z ρ)) source.range ∧ activeAt ρ z := by
    rw [I.Query.read,sat_inst]
    change sat _ (.and source.query.inRange.lift source.visit) ↔ _
    rw [sat_and,sat_lift,atInput ρ z x no]
    refine and_congr ?_ ((atInput ρ z (num 0) no).symm)
    change sat (input ρ z x) (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
      (F.Internal.skip (F.Internal.skip source.range))) ↔ _
    unfold input
    rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip]
    exact ⟨And.right,fun h => ⟨rfl,h⟩⟩
  constructor
  · intro h
    by_cases n : sat (ext x (ext z ρ)) numeric
    · exact Or.inl n
    · exact Or.inr (read.mp (h n))
  · rintro (n|h) neg
    · exact (neg n).elim
    · exact read.mpr h

theorem positiveRow (ρ : Fin 8 → M) (z d : M) (no : ¬ sat (ext z ρ) q.record)
    (pos : sat (ext d (ext z ρ)) positive) (run : activeAt ρ z) (x : M) :
    E ρ x z ↔ B ρ x d := by
  rw [outsideAt ρ z no]
  constructor
  · rintro (n|⟨h,_⟩)
    · exact (not_numeric ρ d x z pos n).elim
    · obtain ⟨p,hp,b⟩ := (source.range_spec ρ x z).mp h
      obtain rfl := positive_unique ρ d p z pos hp
      exact b
  · exact fun b => Or.inr ⟨(source.range_spec ρ x z).mpr ⟨d,pos,b⟩,run⟩

theorem numericRow (ρ : Fin 8 → M) (z n : M) (no : ¬ sat (ext z ρ) q.record)
    (eq : z = pair (num 0) n) (x : M) : E ρ x z ↔ N x n := by
  rw [outsideAt ρ z no,numeric_spec]
  constructor
  · rintro (⟨i,j,xi,zj,ltij⟩|⟨range,_⟩)
    · have e := (pair_inj (zj.symm.trans eq)).2
      exact ⟨i,xi,e ▸ ltij⟩
    · obtain ⟨d,pos,_⟩ := (source.range_spec ρ x z).mp range
      obtain ⟨t,b,h⟩ := (positive_spec ρ d z).mp pos
      have p := pair_pos d t
      rw [(pair_inj (h.symm.trans eq)).1] at p
      exact (lt_irrefl _ p).elim
  · rintro ⟨i,xi,l⟩
    exact Or.inl ⟨i,n,xi,eq,l⟩

/-- In the third case distinguish a restriction row from a productive
outside row. The latter has a nonzero cell, even at marker zero. -/
theorem shape (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (G.UnitPA.first source.path))
    (z : M) :
    (∀ x, ¬ E ρ x z) ∨
    (∃ n, z = pair (num 0) n ∧ ∀ x, E ρ x z ↔ N x n) ∨
    ∃ d, (∀ x, E ρ x z ↔ B ρ x d) ∧
      ((d = p ∧ sat (ext z ρ) q.record) ∨ (Live ρ ∧ (O ρ z → lt (num 0) p))) := by
  by_cases h : ∃ x, E ρ x z
  · obtain ⟨x,hx⟩ := h
    by_cases recZ : sat (ext z ρ) q.record
    · have ok : sat (ext z ρ) found := by
        simp only [E,edge,sat_and,sat,sat_lift] at hx
        exact (hx.1 recZ).2
      refine Or.inr (Or.inr ⟨p,?_,Or.inl ⟨rfl,recZ⟩⟩)
      intro y
      simp only [E,edge,sat_and,sat,sat_lift,cutAt ρ z recZ]
      exact Iff.trans
        ⟨fun h => (h.1 recZ).1,fun h => ⟨fun _ => ⟨h,ok⟩,fun n => (n recZ).elim⟩⟩
        (oldMarker ρ p hp y)
    · rcases (outsideAt ρ z recZ x).mp hx with h|⟨range,run⟩
      · obtain ⟨_,n,_,eq,_⟩ := (numeric_spec ρ x z).mp h
        exact Or.inr (Or.inl ⟨n,eq,numericRow ρ z n recZ eq⟩)
      · obtain ⟨d,pos,_⟩ := (source.range_spec ρ x z).mp range
        refine Or.inr (Or.inr ⟨d,positiveRow ρ z d recZ pos run,Or.inr ⟨⟨z,recZ,run⟩,?_⟩⟩)
        intro old
        obtain ⟨t,b,e⟩ := (positive_spec ρ d z).mp pos
        apply positiveThreshold ρ ((oldMarker ρ p hp z).mp old) e
        intro bad
        have v := pair_pos d t
        rw [bad] at v
        exact lt_irrefl _ v
  · exact Or.inl (fun x e => h ⟨x,e⟩)

end LTF.LI

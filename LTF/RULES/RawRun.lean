import LTF.RULES.RawRec

/-! Totality and uniqueness of each fixed Raw program on arbitrary PA
model inputs, using the original graph compiler. -/
namespace LTF.RULES.RawRun
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRec (Total Functional)

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d f : B.Raw.A} {x y : M}

theorem compIff :
    Runs (.comp f a) x y ↔ ∃ u, Runs a x u ∧ Runs f u y := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.comp f a).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
  <;> rfl

theorem pairIff :
    Runs (.pair a b) x y ↔
      ∃ u, Runs a x u ∧ ∃ v, Runs b x v ∧ y = pair u v := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.pair a b).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
  <;> rfl

theorem addIff :
    Runs (.add a b) x y ↔
      ∃ u, Runs a x u ∧ ∃ v, Runs b x v ∧ y = add u v := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.add a b).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,sat_ex,sat_and,satGraph,sat,val_lift,val]
  <;> rfl

theorem hdIff :
    Runs (.hd a) x y ↔
      ∃ u, Runs a x u ∧ ((u = num 0 ∧ y = num 0) ∨ ∃ v, u = pair y v) := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.hd a).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,B.Raw.proj,↓reduceIte,satUnion,sat_ex,sat_and,
    satGraph,sat,valPair,val_lift,val]
  <;> rfl

theorem tlIff :
    Runs (.tl a) x y ↔
      ∃ u, Runs a x u ∧ ((u = num 0 ∧ y = num 0) ∨ ∃ v, u = pair v y) := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.tl a).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,B.Raw.proj,Bool.false_eq_true,↓reduceIte,satUnion,sat_ex,
    sat_and,satGraph,sat,valPair,val_lift,val]
  <;> rfl

theorem ifIff :
    Runs (.ite a b c d) x y ↔ ∃ u, Runs a x u ∧ ∃ v, Runs b x v ∧
      ((u = v ∧ Runs c x y) ∨ (u ≠ v ∧ Runs d x y)) := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.ite a b c d).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,B.Raw.branch,sat_ex,sat_and,satGraph,
    satUnion,sat,val_lift,val]
  <;> rfl

private theorem satLe (ρ : Fin n → M) (a b : Term n) :
    sat ρ (B.Order.le a b) ↔ le (val ρ a) (val ρ b) := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  constructor
  · rintro ⟨t,h⟩
    rw [h]
    exact le_add_right _ _
  · rintro (h | h)
    · obtain ⟨t,e⟩ := lt_iff_add.mp h
      exact ⟨S t,e⟩
    · exact ⟨num 0,h.symm.trans (add_zero _).symm⟩

def Difference (a b y : M) := add y b = a ∨ (y = num 0 ∧ le a b)

theorem subIff :
    Runs (.sub a b) x y ↔
      ∃ u, Runs a x u ∧ ∃ v, Runs b x v ∧ Difference u v y := by
  change sat (ext x (ext y Fin.elim0)) ((B.Raw.A.sub a b).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,B.Raw.minus,sat_ex,sat_and,satGraph,
    satUnion,satLe,sat,val_lift,val,Difference]
  <;> rfl

private theorem differenceZero {a b y : M} (h : add y b = a) (l : le a b) :
    y = num 0 := by
  rcases zero_or_succ y with e | ⟨j,e⟩
  · exact e
  · subst y
    have low : lt b a := by
      rw [← h,add_comm]
      exact lt_of_add_pos b j
    exact (not_lt_of_le l low).elim

theorem differenceTotal (a b : M) : ∃ y, Difference a b y := by
  rcases lt_trichotomy a b with low | eq | high
  · exact ⟨num 0,.inr ⟨rfl,.inl low⟩⟩
  · exact ⟨num 0,.inr ⟨rfl,.inr eq⟩⟩
  · obtain ⟨z,e⟩ := lt_iff_add.mp high
    exact ⟨S z,.inl ((add_comm _ _).trans e.symm)⟩

theorem differenceUnique {a b y z : M}
    (h : Difference a b y) (g : Difference a b z) : y = z := by
  rcases h with h | ⟨rfl,l⟩
  · rcases g with g | ⟨rfl,l⟩
    · exact add_right_cancel (h.trans g.symm)
    · exact differenceZero h l
  · rcases g with g | ⟨rfl,_⟩
    · exact (differenceZero g l).symm
    · rfl

theorem regular (p : B.Raw.A) : Total (Runs (M := M) p) ∧ Functional (Runs (M := M) p) := by
  induction p with
  | id => exact ⟨fun x => ⟨x,rfl⟩,fun _ _ _ h g => h.trans g.symm⟩
  | lit k => exact ⟨fun x => ⟨num k,rfl⟩,fun _ _ _ h g => h.trans g.symm⟩
  | hd a ih =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      rcases H.zero_or_pair u with rfl | ⟨v,w,rfl⟩
      · exact ⟨num 0,hdIff.mpr ⟨num 0,hu,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨v,hdIff.mpr ⟨pair v w,hu,.inr ⟨w,rfl⟩⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,ly⟩ := hdIff.mp hy
      obtain ⟨v,hv,lz⟩ := hdIff.mp hz
      obtain rfl := ih.2 x u v hu hv
      rcases ly with ⟨e,ey⟩ | ⟨a,e⟩
      · rcases lz with ⟨_,ez⟩ | ⟨b,f⟩
        · exact ey.trans ez.symm
        · exact (nonzero z b (f.symm.trans e)).elim
      · rcases lz with ⟨f,_⟩ | ⟨b,f⟩
        · exact (nonzero y a (e.symm.trans f)).elim
        · exact (pair_inj (e.symm.trans f)).1
  | tl a ih =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      rcases H.zero_or_pair u with rfl | ⟨v,w,rfl⟩
      · exact ⟨num 0,tlIff.mpr ⟨num 0,hu,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨w,tlIff.mpr ⟨pair v w,hu,.inr ⟨v,rfl⟩⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,ly⟩ := tlIff.mp hy
      obtain ⟨v,hv,lz⟩ := tlIff.mp hz
      obtain rfl := ih.2 x u v hu hv
      rcases ly with ⟨e,ey⟩ | ⟨a,e⟩
      · rcases lz with ⟨_,ez⟩ | ⟨b,f⟩
        · exact ey.trans ez.symm
        · exact (nonzero b z (f.symm.trans e)).elim
      · rcases lz with ⟨f,_⟩ | ⟨b,f⟩
        · exact (nonzero a y (e.symm.trans f)).elim
        · exact (pair_inj (e.symm.trans f)).2
  | pair a b ih jh =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      obtain ⟨v,hv⟩ := jh.1 x
      exact ⟨pair u v,pairIff.mpr ⟨u,hu,v,hv,rfl⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,v,hv,ey⟩ := pairIff.mp hy
      obtain ⟨r,hr,s,hs,ez⟩ := pairIff.mp hz
      rw [ey,ez,ih.2 x u r hu hr,jh.2 x v s hv hs]
  | add a b ih jh =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      obtain ⟨v,hv⟩ := jh.1 x
      exact ⟨add u v,addIff.mpr ⟨u,hu,v,hv,rfl⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,v,hv,ey⟩ := addIff.mp hy
      obtain ⟨r,hr,s,hs,ez⟩ := addIff.mp hz
      rw [ey,ez,ih.2 x u r hu hr,jh.2 x v s hv hs]
  | sub a b ih jh =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      obtain ⟨v,hv⟩ := jh.1 x
      obtain ⟨y,hy⟩ := differenceTotal u v
      exact ⟨y,subIff.mpr ⟨u,hu,v,hv,hy⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,v,hv,ey⟩ := subIff.mp hy
      obtain ⟨r,hr,s,hs,ez⟩ := subIff.mp hz
      rw [ih.2 x u r hu hr,jh.2 x v s hv hs] at ey
      exact differenceUnique ey ez
  | comp f a ih jh =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := jh.1 x
      obtain ⟨y,hy⟩ := ih.1 u
      exact ⟨y,compIff.mpr ⟨u,hu,hy⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,ry⟩ := compIff.mp hy
      obtain ⟨v,hv,rz⟩ := compIff.mp hz
      rw [jh.2 x u v hu hv] at ry
      exact ih.2 v y z ry rz
  | ite a b c d ih jh kh lh =>
    constructor
    · intro x
      obtain ⟨u,hu⟩ := ih.1 x
      obtain ⟨v,hv⟩ := jh.1 x
      by_cases e : u = v
      · obtain ⟨y,hy⟩ := kh.1 x
        exact ⟨y,ifIff.mpr ⟨u,hu,v,hv,.inl ⟨e,hy⟩⟩⟩
      · obtain ⟨y,hy⟩ := lh.1 x
        exact ⟨y,ifIff.mpr ⟨u,hu,v,hv,.inr ⟨e,hy⟩⟩⟩
    · intro x y z hy hz
      obtain ⟨u,hu,v,hv,branchY⟩ := ifIff.mp hy
      obtain ⟨r,hr,s,hs,branchZ⟩ := ifIff.mp hz
      rw [ih.2 x u r hu hr,jh.2 x v s hv hs] at branchY
      rcases branchY with ⟨e,ry⟩ | ⟨e,ry⟩
      · rcases branchZ with ⟨_,rz⟩ | ⟨ne,_⟩
        · exact kh.2 x y z ry rz
        · exact (ne e).elim
      · rcases branchZ with ⟨eq,_⟩ | ⟨_,rz⟩
        · exact (e eq).elim
        · exact lh.2 x y z ry rz
  | prim a b f ih jh kh =>
    constructor
    · intro x
      obtain ⟨d,hd⟩ := ih.1 x
      obtain ⟨k,hk⟩ := jh.1 x
      obtain ⟨y,hy⟩ := RawRec.total (RawRec.runDef f) kh.1 x d k
      exact ⟨y,(RawRec.runPrim a b f x y).mpr ⟨d,hd,k,hk,hy⟩⟩
    · intro x y z hy hz
      obtain ⟨d,hd,k,hk,ry⟩ := (RawRec.runPrim a b f x y).mp hy
      obtain ⟨e,he,l,hl,rz⟩ := (RawRec.runPrim a b f x z).mp hz
      rw [ih.2 x d e hd he,jh.2 x k l hk hl] at ry
      exact RawRec.unique (RawRec.runDef f) kh.1 kh.2 ry rz

theorem total (f : B.Raw.A) (x : M) : ∃ y, Runs f x y := (regular f).1 x

theorem unique {f : B.Raw.A} {x y z : M} (h : Runs f x y) (g : Runs f x z) : y = z :=
  (regular f).2 x y z h g

#print axioms regular
#print axioms total
#print axioms unique
end LTF.RULES.RawRun

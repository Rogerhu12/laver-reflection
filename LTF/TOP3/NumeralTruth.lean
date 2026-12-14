import LTF.TOP3.NumeralArithmetic
import LTF.TOP3.ExternalOmega

/-!
# Arithmetic truth on the distinguished numerals

Bounded quantifiers are absolute because every member of a distinguished
numeral lies in the same arithmetic copy. Unbounded quantifiers require
an additional argument that the internal naturals have no further names.
-/
namespace LTF.TOP3.Reading.Numbers
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {R : Reading a ρ r} (N : R.Numbers)
  {n : Nat}

theorem term (σ : Fin n → M) (t : Term n) (z : α) :
    TV r (N.obj ∘ σ) t z ↔ z = N.obj (val σ t) := by
  induction t generalizing z with
  | var i => exact eq_comm
  | num k => exact N.integer k z
  | add t u ih jh =>
    rw [TV,val]
    constructor
    · rintro ⟨x,y,hx,hy,e⟩
      rw [(ih x).mp hx,(jh y).mp hy] at e
      exact (N.addition _ _ _).mp e
    · intro e
      exact ⟨_,_,(ih _).mpr rfl,(jh _).mpr rfl,(N.addition _ _ _).mpr e⟩
  | mul t u ih jh =>
    rw [TV,val]
    constructor
    · rintro ⟨x,y,hx,hy,e⟩
      rw [(ih x).mp hx,(jh y).mp hy] at e
      exact (N.multiplication _ _ _).mp e
    · intro e
      exact ⟨_,_,(ih _).mpr rfl,(jh _).mpr rfl,(N.multiplication _ _ _).mpr e⟩
  | pow t u ih jh =>
    rw [TV,val]
    constructor
    · rintro ⟨x,y,hx,hy,e⟩
      rw [(ih x).mp hx,(jh y).mp hy] at e
      exact (N.exponentiation _ _ _).mp e
    · intro e
      exact ⟨_,_,(ih _).mpr rfl,(jh _).mpr rfl,(N.exponentiation _ _ _).mpr e⟩

theorem equal (σ : Fin n → M) (t u : Term n) :
    Sat r (N.obj ∘ σ) (.eq t u) ↔ sat σ (.eq t u) := by
  rw [Sat,sat]
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rw [(N.term σ t x).mp hx,(N.term σ u y).mp hy] at e
    exact N.inj e
  · intro e
    exact ⟨_,_,(N.term σ t _).mpr rfl,(N.term σ u _).mpr rfl,congrArg N.obj e⟩

theorem less (σ : Fin n → M) (t u : Term n) :
    Sat r (N.obj ∘ σ) (.lt t u) ↔ sat σ (.lt t u) := by
  rw [Sat,sat]
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rw [(N.term σ t x).mp hx,(N.term σ u y).mp hy] at e
    exact (N.lt_iff _ _).mp e
  · intro e
    exact ⟨_,_,(N.term σ t _).mpr rfl,(N.term σ u _).mpr rfl,N.strict e⟩

theorem extend (σ : Fin n → M) (x : M) :
    extendVal (N.obj x) (N.obj ∘ σ) = N.obj ∘ ext x σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem guardAt (σ : Fin n → M) (t : Term n) (z : α) :
    Sat r (extendVal z (N.obj ∘ σ)) (.lt (.var 0) t.lift) ↔
      ∃ i, lt i (val σ t) ∧ z = N.obj i := by
  rw [← N.members,Sat]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    change z = x at hx
    rw [← hx,(N.term σ t y).mp ((tv_lift ..).mp hy)] at h
    exact h
  · intro h
    exact ⟨z,_,rfl,(tv_lift ..).mpr ((N.term σ t _).mpr rfl),h⟩

private theorem guarded (σ : Fin n → M) (t : Term n) (p : Form (n+1))
    (read : ∀ τ, Sat r (N.obj ∘ τ) p ↔ sat τ p) :
    Sat r (N.obj ∘ σ) (.all (.imp (.lt (.var 0) t.lift) p)) ↔
      sat σ (.all (.imp (.lt (.var 0) t.lift) p)) := by
  change (∀ z, InOmega r z →
    Sat r (extendVal z (N.obj ∘ σ)) (.lt (.var 0) t.lift) →
    Sat r (extendVal z (N.obj ∘ σ)) p) ↔
    ∀ i, sat (ext i σ) (.lt (.var 0) t.lift) → sat (ext i σ) p
  constructor
  · intro h i hi
    apply (read _).mp
    rw [← N.extend]
    exact h _ (N.natural i) ((N.guardAt σ t _).mpr
      ⟨i,by simpa only [sat,val,ext_zero,val_lift] using hi,rfl⟩)
  · intro h z _ hz
    obtain ⟨i,hi,rfl⟩ := (N.guardAt σ t _).mp hz
    rw [N.extend]
    exact (read _).mpr (h i (by simpa only [sat,val,ext_zero,val_lift] using hi))

theorem bounded (p : BForm n) (σ : Fin n → M) :
    Sat r (N.obj ∘ σ) p.toForm ↔ sat σ p.toForm := by
  induction p with
  | eq t u => exact N.equal σ t u
  | lt t u => exact N.less σ t u
  | neg p ih => exact not_congr (ih σ)
  | imp p q ih jh => exact imp_congr (ih σ) (jh σ)
  | and p q ih jh => exact not_congr (imp_congr (ih σ) (not_congr (jh σ)))
  | all t p ih => exact N.guarded σ t p.toForm ih
  | ex t p ih =>
    change (¬ ∀ z, InOmega r z → ¬ ¬
      (Sat r (extendVal z (N.obj ∘ σ)) (.lt (.var 0) t.lift) →
        ¬ Sat r (extendVal z (N.obj ∘ σ)) p.toForm)) ↔
      (¬ ∀ i, ¬ ¬ (sat (ext i σ) (.lt (.var 0) t.lift) → ¬ sat (ext i σ) p.toForm))
    have nn (P : Prop) : (¬ ¬ P) ↔ P := ⟨Classical.byContradiction,fun p u => u p⟩
    simp only [nn]
    exact not_congr (N.guarded σ t (.neg p.toForm) (fun τ => not_congr (ih τ)))

theorem absolute (cover : ∀ z, InOmega r z → ∃ i, z = N.obj i)
    (p : Form n) (σ : Fin n → M) : Sat r (N.obj ∘ σ) p ↔ sat σ p := by
  induction p with
  | eq t u => exact N.equal σ t u
  | lt t u => exact N.less σ t u
  | neg p ih => exact not_congr (ih σ)
  | imp p q ih jh => exact imp_congr (ih σ) (jh σ)
  | all p ih =>
    constructor
    · intro h x
      apply (ih _).mp
      rw [← N.extend]
      exact h _ (N.natural x)
    · intro h z hz
      obtain ⟨x,rfl⟩ := cover z hz
      rw [N.extend]
      exact (ih _).mpr (h x)

theorem ofMinimum (small : LabelMinimum a ρ) {w : α} (ord : G.Ordinal r w)
    (omega : ∀ x, r x w ↔ InOmega r x) (p : Form n) (σ : Fin n → M) :
    Sat r (N.obj ∘ σ) p ↔ sat σ p := by
  apply N.absolute
  intro z hz
  obtain ⟨i,t⟩ := (R.omega_iff_numeral small ord omega N.extn N.put z).mp
    ((omega z).mpr hz)
  exact ⟨i,t.unique (N.path i) N.extn⟩

#print axioms bounded
#print axioms absolute
#print axioms ofMinimum
end LTF.TOP3.Reading.Numbers

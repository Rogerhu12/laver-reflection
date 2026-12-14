import LTF.TOP3.NumeralPath
import LTF.TOP3.Local

/-!
# Arithmetic order on the distinguished copy of the numerals

The object at position m is independent of the arithmetic list chosen
at length m. All its members arise from earlier PA positions, whether
or not there are further numbers in the set structure.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {R : Reading a ρ r}

structure Numbers (R : Reading a ρ r) where
  obj : M → α
  path : ∀ i, R.Numeral i (obj i)
  extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y
  put : Critical.Adjoin r

namespace Numbers

theorem existsAt (R : Reading a ρ r) (zero : ∃ z, ∀ x, ¬ r x z)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (put : Critical.Adjoin r) : Nonempty R.Numbers := by
  have pick (i : M) : ∃ x, R.Numeral i x := by
    obtain ⟨h,X,e⟩ := R.adjoinHistory i zero put
    exact ⟨X,h,e⟩
  exact ⟨⟨fun i => Classical.choose (pick i),fun i => Classical.choose_spec (pick i),extn,put⟩⟩

variable (N : R.Numbers)

theorem natural (i : M) : InOmega r (N.obj i) := (N.path i).natural

theorem zero : B.IsNum r 0 (N.obj (num 0)) := by
  obtain ⟨_,t⟩ := N.path (num 0)
  obtain ⟨z,first,hz⟩ := t.first
  exact (R.cellUnique first t.last) ▸ (show B.IsNum r 0 z from hz)

theorem succ (i : M) : B.IsSucc r (N.obj i) (N.obj (S i)) := by
  obtain ⟨y,hy⟩ := N.put (N.obj i) (N.obj i)
  have step : B.IsSucc r (N.obj i) y := hy
  have eq := ((N.path i).step step N.extn N.put).unique (N.path (S i)) N.extn
  exact eq ▸ step

theorem fresh (i : M) : ¬ r (N.obj i) (N.obj i) := by
  obtain ⟨_,t⟩ := N.path i
  exact freshLast t

theorem linkDef :
    ∃ p : M → M → Prop, Definable₂ p ∧ ∀ i d, p i d ↔ R.link d (N.obj i) := by
  obtain ⟨p,dp,read⟩ := R.numeralDef
  have ok := upperDef (a := a) (ρ := ρ)
  refine ⟨fun i d => sat (ext d ρ) a.upper ∧ p i d,?_,?_⟩
  · exact dp_and (app₁ ok (dt_var 1)) (app₂ dp (dt_var 0) (dt_var 1))
  intro i d
  constructor
  · rintro ⟨typed,h⟩
    obtain ⟨x,hx⟩ := (R.typed _).mp typed
    exact ((read i hx).mp h).unique (N.path i) N.extn ▸ hx
  · intro h
    exact ⟨(R.typed _).mpr ⟨_,h⟩,(read i h).mpr (N.path i)⟩

theorem define {P : α → Prop} (check : R.Shown (n := 1) (fun e => P (e 0))) :
    Definable (fun i => P (N.obj i)) := by
  obtain ⟨p,dp,read⟩ := unary (P := P) check
  obtain ⟨q,dq,name⟩ := N.linkDef
  have eq : (fun i => P (N.obj i)) = (fun i => ∃ d, q i d ∧ p d) := by
    funext i
    apply propext
    constructor
    · intro h
      obtain ⟨d,hd⟩ := R.onto (N.obj i)
      exact ⟨d,(name i d).mpr hd,(read hd).mpr h⟩
    · rintro ⟨d,s,t⟩
      exact (read ((name i d).mp s)).mp t
  rw [eq]
  definable

theorem members (m : M) (x : α) : r x (N.obj m) ↔ ∃ i, lt i m ∧ x = N.obj i := by
  have left := N.define (P := fun z => r x z) (Shown.member (Name.parameter R x) (Name.slot R 0))
  have right := N.define (P := fun z => x = z) (Shown.same (Name.parameter R x) (Name.slot R 0))
  let P := fun j => r x (N.obj j) ↔ ∃ i, lt i j ∧ x = N.obj i
  have dp : Definable P := by
    unfold P Definable
    apply dp_iff left
    apply dp_ex
    exact dp_and (dp_lt (dt_var 0) (dt_var 1)) (app₁ right (dt_var 0))
  refine induction_on m dp ?_ ?_
  · exact ⟨fun h => (N.zero x h).elim,fun ⟨i,h,_⟩ => (not_lt_zero i h).elim⟩
  intro j ih
  refine (N.succ j x).trans ?_
  constructor
  · rintro (old|last)
    · obtain ⟨i,small,eq⟩ := ih.mp old
      exact ⟨i,lt_trans small (lt_succ_self _),eq⟩
    · exact ⟨j,lt_succ_self _,last⟩
  · rintro ⟨i,small,eq⟩
    rcases lt_succ.mp small with low|rfl
    · exact .inl (ih.mpr ⟨i,low,eq⟩)
    · exact .inr eq

theorem strict {i j : M} (h : lt i j) : r (N.obj i) (N.obj j) :=
  (N.members j (N.obj i)).mpr ⟨i,h,rfl⟩

theorem inj {i j : M} (h : N.obj i = N.obj j) : i = j := by
  rcases lt_trichotomy i j with low|eq|high
  · have e := N.strict low
    rw [h] at e
    exact (N.fresh _ e).elim
  · exact eq
  · have e := N.strict high
    rw [h] at e
    exact (N.fresh _ e).elim

theorem lt_iff (i j : M) : r (N.obj i) (N.obj j) ↔ lt i j := by
  refine ⟨fun h => ?_,N.strict⟩
  obtain ⟨k,low,e⟩ := (N.members _ _).mp h
  exact (N.inj e).symm ▸ low

#print axioms linkDef
#print axioms members
#print axioms lt_iff
end Numbers
end LTF.TOP3.Reading

import LTF.G.Ranks
import LTF.TOP3.NumeralPath

/-!
# A constraint on ranking the arithmetic representatives

An order that minimizes every PA-definable nonempty class of names
forces the interpreted naturals to be precisely the numeral histories.
Minimizing just the objects represented by individual rows has a
different quantifier. The proof applies the stronger property once,
to the potential extra numbers.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {w : α}

def LabelMinimum (a : I.Levels) (ρ : Fin 8 → M) :=
  ∀ p : M → Prop, Definable p → (∃ d, sat (ext d ρ) a.upper ∧ p d) →
    ∃ d, sat (ext d ρ) a.upper ∧ p d ∧
      ∀ b, sat (ext b (ext d ρ)) a.edge → sat (ext b ρ) a.upper → ¬ p b

variable (R : Reading a ρ r)

theorem classMinimum (small : LabelMinimum a ρ) {P : α → Prop}
    (check : ∃ p : M → Prop, Definable p ∧ ∀ {d x}, R.link d x → (p d ↔ P x))
    (ne : ∃ x, P x) : ∃ x, P x ∧ ∀ y, r y x → ¬ P y := by
  obtain ⟨p,dp,read⟩ := check
  obtain ⟨X,yes⟩ := ne
  obtain ⟨b,hb⟩ := R.onto X
  obtain ⟨d,hd,pd,low⟩ := small p dp ⟨b,(R.typed b).mpr ⟨X,hb⟩,(read hb).mpr yes⟩
  obtain ⟨x,hx⟩ := (R.typed d).mp hd
  refine ⟨x,(read hx).mp pd,?_⟩
  intro y hy py
  obtain ⟨c,hc⟩ := R.onto y
  obtain ⟨e,edge,he⟩ := (R.mem hc hx).mpr hy
  exact low e edge ((R.typed e).mpr ⟨y,he⟩) ((read he).mpr py)

private theorem inductAt {P : α → Prop} (ord : G.Ordinal r w)
    (omega : ∀ x, r x w ↔ InOmega r x)
    (first : (∃ x, InOmega r x ∧ ¬ P x) →
      ∃ x, (InOmega r x ∧ ¬ P x) ∧ ∀ y, r y x → ¬ (InOmega r y ∧ ¬ P y))
    (zero : ∀ z, (∀ y, ¬ r y z) → P z)
    (next : ∀ i j, P i → B.IsSucc r i j → P j) :
    ∀ x, InOmega r x → P x := by
  intro x hx
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,⟨hu,out⟩,least⟩ := first ⟨x,hx,fail⟩
  have uw := (omega u).mpr hu
  have no : ¬ r u u := fun e => least u e ⟨hu,out⟩
  apply no
  apply (Critical.natural u).mp hu u
  · intro z empty
    have zw := (omega z).mpr ((Critical.natural z).mpr (fun _ b _ => b z empty))
    rcases ord.2.2 z u zw uw with eq|zu|uz
    · exact (out (eq ▸ zero z empty)).elim
    · exact zu
    · exact (empty u uz).elim
  · intro i iu j step
    have ni := (omega i).mp (ord.1 u uw i iu)
    have pi : P i := Classical.byContradiction (fun bad => least i iu ⟨ni,bad⟩)
    have jw := (omega j).mpr ((Critical.natural j).mpr
      (fun s b k => k i ((Critical.natural i).mp ni s b k) j step))
    rcases ord.2.2 j u jw uw with eq|ju|uj
    · exact (out (eq ▸ next i j pi step)).elim
    · exact ju
    · rcases (step u).mp uj with ui|eq
      · exact (no (ord.2.1 u uw i iu u ui)).elim
      · subst i
        exact (no iu).elim

theorem omega_iff_numeral (small : LabelMinimum a ρ) (ord : G.Ordinal r w)
    (omega : ∀ x, r x w ↔ InOmega r x)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (put : Critical.Adjoin r) (x : α) :
    r x w ↔ ∃ m, R.Numeral m x := by
  rw [omega]
  refine ⟨?_,fun ⟨_,t⟩ => t.natural⟩
  let P := fun y => ∃ m, R.Numeral m y
  refine inductAt (P := P) ord omega ?_ ?_ ?_ x
  · apply R.classMinimum small
    obtain ⟨p,dp,numAt⟩ := R.numeralDef
    obtain ⟨n,dn,natAt⟩ := R.detectInOmega
    refine ⟨fun d => n d ∧ ¬ ∃ m, p m d,?_,?_⟩
    · unfold Definable
      definable
    · intro b y link
      exact and_congr (natAt link) (not_congr (exists_congr fun m => numAt m link))
  · exact fun z hz => ⟨num 0,Numeral.zero R hz⟩
  · rintro i j ⟨m,t⟩ step
    exact ⟨S m,t.step step extn put⟩

#print axioms classMinimum
#print axioms omega_iff_numeral
end LTF.TOP3.Reading

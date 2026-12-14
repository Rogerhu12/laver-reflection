import LTF.TOP3.NameCert

/-! T3-R. Internal widths for the second ordinal coordinate of a
name. Increasing the first-coordinate cutoff by one is enough for
one arithmetic operation on any two old numeral labels. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}


def grow (b : M) := S (add (add b b) (add (mul b b) (pow (S b) b)))

def WidthChart (c : M) := ∀ i x, mark c i x →
  (i = num 0 ∧ x = num 0) ∨ ∃ k y, i = S k ∧ x = grow y ∧ mark c k y

def Width (i x : M) := ∃ c, WidthChart c ∧ mark c i x
def Fits (u k : M) := ∃ b, Width u b ∧ lt k b

theorem widthDef : Definable₂ (Width (M := M)) := by
  unfold Definable₂ Width WidthChart grow mark bit pair S
  definable

theorem fitsDef : Definable₂ (Fits (M := M)) := by
  have d := widthDef (M := M)
  unfold Definable₂ Fits
  definable

variable [IsPA M]

private theorem baseWidth : Width (num 0 : M) (num 0) := by
  obtain ⟨w,r⟩ := insertMark (num 0 : M) (num 0) (num 0)
  exact ⟨w,fun i x h => .inl (((r i x).mp h).resolve_left (no_mark i x)),
    (r _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem Width.step (p : Width i x) : Width (S i) (grow x) := by
  obtain ⟨c,g,h⟩ := p
  obtain ⟨w,r⟩ := insertMark c (S i) (grow x)
  have l : Covers c w := fun i x p => (r i x).mpr (.inl p)
  refine ⟨w,?_,(r _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro n y t
  rcases (r n y).mp t with q|⟨rfl,rfl⟩
  · rcases g _ _ q with a|⟨k,b,e,f,m⟩
    · exact .inl a
    · exact .inr ⟨k,b,e,f,l _ _ m⟩
  · exact .inr ⟨i,x,rfl,rfl,l _ _ h⟩

theorem widthTotal (i : M) : ∃ x, Width i x := by
  have d := widthDef (M := M)
  apply induction_on (P := fun i => ∃ x, Width i x) i (by definable)
  · exact ⟨_,baseWidth⟩
  rintro _ ⟨_,t⟩
  exact ⟨_,t.step⟩

theorem Width.unique (a : Width i x) (b : Width i y) : x = y := by
  let P := fun k : M => ∀ v w : M, Width k v → Width k w → v = w
  have d := widthDef (M := M)
  have dp : Definable P := by
    unfold P
    definable
  have go : P i := by
    apply strong_induction_on i dp
    rintro k ih v w ⟨c,f,p⟩ ⟨e,g,q⟩
    rcases f _ _ p with ⟨rfl,rfl⟩|⟨m,a,rfl,rfl,h⟩
    · rcases g _ _ q with ⟨_,rfl⟩|⟨l,_,z,_⟩
      · rfl
      · have bad := zero_lt_succ l
        rw [← z] at bad
        exact (lt_irrefl _ bad).elim
    rcases g _ _ q with ⟨z,_⟩|⟨l,b,z,rfl,t⟩
    · have bad := zero_lt_succ m
      rw [z] at bad
      exact (lt_irrefl _ bad).elim
    have eq : m = l := add_right_cancel z
    subst l
    rw [ih m (lt_succ_self _) a b ⟨c,f,h⟩ ⟨e,g,t⟩]
  exact go x y a b

noncomputable def width (u : M) := Classical.choose (widthTotal u)

theorem widthSpec (u : M) : Width u (width u) := Classical.choose_spec (widthTotal u)

theorem widthStep (u : M) : width (S u) = grow (width u) :=
  (widthSpec _).unique (widthSpec u).step

theorem fits_iff : Fits u k ↔ lt k (width u) := by
  constructor
  · rintro ⟨b,g,h⟩
    rw [g.unique (widthSpec u)] at h
    exact h
  exact fun h => ⟨_,widthSpec u,h⟩

theorem grow_lt (b : M) : lt b (grow b) :=
  lt_succ.mpr (le_trans (le_add_right _ _) (le_add_right _ _))

theorem widthNext (u : M) : lt (width u) (width (S u)) := by
  rw [widthStep]
  exact grow_lt _

theorem widthMono (p : le u v) : le (width u) (width v) := by
  let P := fun y => le u y → ∀ b, Width y b → le (width u) b
  have d := widthDef (M := M)
  have dp : Definable P := by
    unfold P le
    definable
  have go : P v := by
    apply strong_induction_on v dp
    intro y ih e b hb
    rw [hb.unique (widthSpec y)]
    rcases e with g|rfl
    · obtain ⟨k,rfl⟩ := pos_is_succ (lt_of_le_of_lt (zero_le _) g)
      exact le_trans (ih k (lt_succ_self _) (lt_succ.mp g) _ (widthSpec _))
        (le_of_lt (widthNext _))
    · exact le_refl _
  exact go p _ (widthSpec v)

theorem widthLarge (u : M) : le u (width u) := by
  have d := widthDef (M := M)
  have go : ∀ b, Width u b → le u b := by
    apply induction_on (P := fun n => ∀ b, Width n b → le n b) u
    · unfold le
      definable
    · exact fun _ _ => zero_le _
    intro n ih b h
    rw [h.unique (widthSpec _)]
    exact succ_le_of_lt (lt_of_le_of_lt (ih _ (widthSpec n)) (widthNext _))
  exact go _ (widthSpec _)

theorem Fits.mono (h : Fits u k) (l : le u v) : Fits v k :=
  fits_iff.mpr (lt_of_lt_of_le (fits_iff.mp h) (widthMono l))

theorem oldFits (h : lt k u) : Fits u k :=
  fits_iff.mpr (lt_of_lt_of_le h (widthLarge _))

#print axioms widthLarge
#print axioms widthMono
end LTF.TOP3.Command.Names

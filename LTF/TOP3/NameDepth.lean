import LTF.TOP3.NameScale

/-! T3-R. The ordinal and finite-set part of H6 with simultaneous
bounds on the two ordinal coordinates and on the nesting of bags. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}


def Shape (u c d x : M) :=
  (∃ i k, x = ord i k ∧ lt i u ∧ Fits u k) ∨
  ∃ m s, x = bag s ∧ lt m d ∧ normal s ∧ ∀ y, bit s y → mark c m y

def Closed (u c : M) := ∀ d x, mark c d x → Shape u c d x
def Depth (u d x : M) := ∃ c, Closed u c ∧ mark c d x

theorem closedDef (u : M) : Definable (Closed u) := by
  have df := fitsDef (M := M)
  have dn := dpNormal (M := M)
  have db : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable Closed Shape ord bag mark pair S
  definable

theorem depthDef (u : M) : Definable₂ (Depth u) := by
  have dc := closedDef u
  unfold Definable₂ Depth mark bit pair S
  definable

variable [IsPA M]

theorem Shape.mono (f : Shape u c d x) (g : Covers c e)
    (l : le u v) (b : le d n) : Shape v e n x := by
  rcases f with ⟨i,k,rfl,p,q⟩|⟨m,s,rfl,h,a,t⟩
  · exact .inl ⟨i,k,rfl,lt_of_lt_of_le p l,q.mono l⟩
  · exact .inr ⟨m,s,rfl,lt_of_lt_of_le h b,a,fun y f => g _ _ (t y f)⟩

theorem closedFamily (u : M) : Family (Closed u) := by
  refine ⟨closedDef u,fun d x g => (no_mark d x g).elim,?_⟩
  intro c e hc he
  obtain ⟨w,eq⟩ := join c e
  have l : Covers c w := fun x y h => (eq x y).mpr (.inl h)
  have r : Covers e w := fun x y h => (eq x y).mpr (.inr h)
  refine ⟨w,?_,l,r⟩
  intro d x p
  rcases (eq d x).mp p with f|f
  · exact (hc d x f).mono l (le_refl _) (le_refl _)
  · exact (he d x f).mono r (le_refl _) (le_refl _)

theorem adjoin (h : Closed u c) (f : Shape u c d x) : Depth u d x := by
  obtain ⟨w,t⟩ := insertMark c d x
  have g : Covers c w := fun a b e => (t a b).mpr (.inl e)
  refine ⟨w,?_,(t d x).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro a b p
  rcases (t a b).mp p with r|⟨rfl,rfl⟩
  · exact (h a b r).mono g (le_refl _) (le_refl _)
  · exact f.mono g (le_refl _) (le_refl _)

theorem Depth.mono (h : Depth u d x) (l : le u v) (b : le d n) : Depth v n x := by
  obtain ⟨c,g,e⟩ := h
  exact adjoin (fun i y m => (g i y m).mono (covers_refl c) l (le_refl _))
    ((g _ _ e).mono (covers_refl c) l b)

theorem ordFits (d : M) (i₀ : lt i u) (k₀ : Fits u k) : Depth u d (ord i k) :=
  adjoin (closedFamily u).start (.inl ⟨i,k,rfl,i₀,k₀⟩)

theorem ordDepth (d : M) (i₀ : lt i u) (k₀ : lt k u) : Depth u d (ord i k) :=
  ordFits d i₀ (oldFits k₀)

theorem bagDepth (l : lt m d) (n : normal s) (a : ∀ z, bit s z → Depth u m z) :
    Depth u d (bag s) := by
  let P := fun c z => bit s z → mark c m z
  have dp : Definable₂ P := by
    unfold P mark bit pair S
    definable
  obtain ⟨c,h,t⟩ := gather (closedFamily u) dp (fun g e r => g _ _ (e r)) s (by
    intro z _
    by_cases e : bit s z
    · obtain ⟨c,g,p⟩ := a z e
      exact ⟨c,g,fun _ => p⟩
    · exact ⟨_,(closedFamily u).start,fun t => (e t).elim⟩)
  exact adjoin h (.inr ⟨m,s,rfl,l,n,fun z e => t z (bit_lt e) e⟩)

omit [IsPA M] in
theorem Depth.view (h : Depth u d x) :
    (∃ i k, x = ord i k ∧ lt i u ∧ Fits u k) ∨
    ∃ m s, x = bag s ∧ lt m d ∧ normal s ∧ ∀ y, bit s y → Depth u m y := by
  obtain ⟨c,g,e⟩ := h
  rcases g _ _ e with a|⟨m,s,rfl,l,n,k⟩
  · exact .inl a
  exact .inr ⟨m,s,rfl,l,n,fun y h => ⟨c,g,k _ h⟩⟩

theorem Depth.real (h : Depth u d x) : domain x u := by
  obtain ⟨c,g,e⟩ := h
  let P := fun z => ∃ i, mark c i z
  have dp : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨r,a,_⟩ := code_of dp c (by
    rintro z ⟨i,f⟩
    exact lt_trans (snd_lt_pair i _) (bit_lt f))
  refine ⟨r,(a _).mpr ⟨d,e⟩,?_⟩
  intro z f
  obtain ⟨i,t⟩ := (a _).mp f
  rcases g _ _ t with ⟨i,k,rfl,l,_⟩|⟨m,s,rfl,_,n,p⟩
  · exact .inl ⟨i,k,rfl,lt_trans l (lt_trans (lt_succ_self _) (lt_succ_self _))⟩
  exact .inr (.inr (.inl ⟨s,rfl,n,fun y b => (a y).mpr ⟨m,p y b⟩⟩))

#print axioms Depth.real
#print axioms bagDepth
end LTF.TOP3.Command.Names

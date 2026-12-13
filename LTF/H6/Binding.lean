import LTF.H6.BlockSyntax

/-! Extract a block witness and preserve all previously opened names.
The sign at each of the two nested existential binders is decoded at
a single update that works for every challenge. -/
namespace LTF.H6.Binders
open LTF.A.Model
open Choice (chart Next Positive Negative negCode)
open Tower (names selector)
open Assignment (Admissible Change)
open Diagonal (Lookup)
variable {M : Type} [Ops M]

def Pos (c v : M) := Positive (names (num 0)) (chart selector) c v

def Binds (e d v : M) :=
  Drops e d (num 0) ∧ ∀ j l, d = add j (S l) →
    ∀ x, Gets e j x → Lookup v (add l (num 3)) x

def Realizes (e d p : M) :=
  ∃ v, Binds e d v ∧ Admissible (names (num 0)) v ∧ Pos p v

def Number (x : M) :=
  names (num 0) x ∧ ∃ v, Lookup v (num 0) x ∧
    Admissible (names (num 0)) v ∧
    Pos (num (B.ArithGraph.natural (m := 1) 0).body.code) v

variable [IsPA M] {e v d i x u p q : M}

/-- A witness common to all challenges, with its actual new assignment. -/
theorem choose (a : Pos (existsAt i p) e) :
    ∃ x, names (num 0) x ∧ ∃ v, Next e i x v ∧ Pos p v := by
  have no : Negative (names (num 0)) (chart selector)
      (Diagonal.atom 4 i (negCode p)) e := Choice.negIff.mp a
  obtain ⟨x,dx,_,v,n,c⟩ := Choice.selectorCounter no
  refine ⟨x,dx,v,n,fun b => ?_⟩
  obtain ⟨r,s,k,f,g⟩ := c b
  obtain ⟨t,law⟩ := ((g _ _ k).2.2.1 p).1 rfl
  exact ⟨r,s,t,Classical.byContradiction (fun h => f (law.mpr h)),g⟩

theorem splitConj (a : Pos (conj p q) e) : Pos p e ∧ Pos q e := by
  have no : Negative (names (num 0)) (chart selector)
      (Diagonal.atom 3 p (negCode q)) e := Choice.negIff.mp a
  constructor
  · intro b
    obtain ⟨r,s,k,f,g⟩ := no b
    obtain ⟨t,_,law⟩ := ((g _ _ k).2.2.1 p).2 (negCode q) rfl
    exact ⟨r,s,t,Classical.byContradiction
      (fun bad => f (law.mpr (fun yes => (bad yes).elim))),g⟩
  · intro b
    obtain ⟨r,s,k,f,g⟩ := no b
    obtain ⟨_,t,law⟩ := ((g _ _ k).2.2.1 p).2 (negCode q) rfl
    obtain ⟨j,flip⟩ := ((g _ _ t).2.2.1 q).1 rfl
    exact ⟨r,s,j,Classical.byContradiction
      (fun bad => f (law.mpr (fun _ => flip.mpr bad))),g⟩

theorem appendName (old : Binds e d v) (k : Change v (add d (num 3)) x u) :
    Binds (pair x e) (S d) u := by
  refine ⟨drops_next x old.1,?_⟩
  intro j l eq z hz
  rcases zero_or_succ j with rfl|⟨j,rfl⟩
  · rw [zero_add] at eq
    obtain rfl := succ_inj eq
    rw [gets_unique hz (gets_first x e)]
    exact k.1
  · rw [succ_add] at eq
    have h := succ_inj eq
    have ne : add l (num 3) ≠ add d (num 3) := by
      intro same
      apply lt_irrefl l
      have ld : lt l d := by
        rw [h]
        exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)
      exact (add_right_cancel same).symm ▸ ld
    obtain ⟨a,_,drop⟩ := hz
    have step := drops_cons_iff.mp drop
    exact k.2 _ ne z (old.2 j l h z
      ⟨a,lt_of_lt_of_le (snd_lt_pair z a) (lt_succ.mp step.2.1),step⟩)

theorem readNumber (a : Admissible (names (num 0)) v)
    (pos : Pos (natGuard (add d (num 3))) v)
    (hx : Lookup v (add d (num 3)) x) : Number x := by
  obtain ⟨y,dy,w,k,h⟩ := choose pos
  obtain ⟨eq,body⟩ := splitConj h
  have ne : add d (num 3) ≠ num 0 := by
    rw [numeral 2,add_succ]
    exact succ_ne_zero _
  have copy := k.1.2 _ ne x hx
  have yx := Choice.positiveEq.mp eq y x k.1.1 copy
  subst y
  exact ⟨dy,w,k.1.1,Assignment.preserves a dy k.1,body⟩

/-- Unconditional semantic step at all internal d and q. -/
theorem openName (r : Realizes e d (wrapper d q)) :
    ∃ x, Number x ∧ Realizes (pair x e) (S d) q := by
  obtain ⟨v,bind,av,pos⟩ := r
  obtain ⟨x,dx,u,k,both⟩ := choose pos
  obtain ⟨guard,child⟩ := splitConj both
  have au := Assignment.preserves av dx k.1
  exact ⟨x,readNumber au guard k.1.1,u,appendName bind k.1,au,child⟩

#print axioms choose
#print axioms splitConj
#print axioms appendName
#print axioms openName
end LTF.H6.Binders
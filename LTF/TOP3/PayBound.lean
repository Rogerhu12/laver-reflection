import LTF.TOP3.PayBinary

/-! T3-R. The compiler's guard at internal binding depth. The numerical
upper argument gives a uniform bound on all existential responses
and counterexamples to the bounded arithmetic quantifiers. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff

theorem extend (input : Input a d e) (m : Next e (high d) (History.beta i) t) :
    Input (pair i a) (S d) t := by
  refine ⟨drops_next i input.1,?_⟩
  intro j l depth x hx
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rw [zero_add] at depth
    obtain rfl := succ_inj depth
    rw [gets_unique hx (gets_first i a)]
    exact m.1.1
  · rw [succ_add] at depth
    have eq := succ_inj depth
    obtain ⟨u,_,drop⟩ := hx
    have step := drops_cons_iff.mp drop
    have read : Gets a j x :=
      ⟨u,lt_of_lt_of_le (snd_lt_pair x u) (lt_succ.mp step.2.1),step⟩
    exact (input.fresh (le_refl _) m.1).2 j l eq x read

theorem Room.guard (r : Room e (guardAt d) b) (small : le (num 5) b)
    (hx : Lookup e (high d) x) (hv : Lookup e (high (S d)) (History.beta v)) :
    Response e (guardAt d) (∃ i, lt i v ∧ x = History.beta i) := by
  have l := (r.down (conjLeft_lt ..)).natural small hx
  apply (l.both fun _ => Response.mem hx hv).change
  exact ⟨fun h => (History.below ..).mp h.2,
    fun ⟨i,hi,eq⟩ => ⟨⟨i,eq⟩,(History.below ..).mpr ⟨i,hi,eq⟩⟩⟩

theorem Room.forallBound {R : M → Prop}
    (r : Room e (bin 4 (high d) (bin 3 (guardAt d) q)) b)
    (input : Input a d e) (small : le (num 5) b) (pay : le (History.beta v) b)
    (hv : Lookup e (high (S d)) (History.beta v))
    (child : ∀ i, lt i v → ClaimAt (S d) (pair i a) q (R i) b) :
    Response e (bin 4 (high d) (bin 3 (guardAt d) q)) (∀ i, lt i v → R i) := by
  constructor
  · intro yes
    apply r.all
    intro x _ t m rt
    have guard := (rt.down (Choice.leftSmall ..)).guard small m.1.1
      (m.1.2 _ (Ne.symm (adjacent d)) _ hv)
    by_cases ok : ∃ i, lt i v ∧ x = History.beta i
    · obtain ⟨i,hi,rfl⟩ := ok
      exact Free.Intro.right
        ((child i hi t (extend input m) (rt.down (Choice.rightSmall ..))).1 (yes i hi))
    · exact Free.Intro.left (guard.2 ok)
  · intro no
    obtain ⟨i,hi,fail⟩ : ∃ i, lt i v ∧ ¬ R i :=
      Classical.byContradiction fun h => no fun i hi =>
        Classical.byContradiction fun u => h ⟨i,hi,u⟩
    apply r.counter (Names.finite_dom i (num 0))
      (le_trans (le_of_lt (betaInc hi)) pay)
    intro t m rt
    have guard := (rt.down (Choice.leftSmall ..)).guard small m.1.1
      (m.1.2 _ (Ne.symm (adjacent d)) _ hv)
    exact Free.Intro.denyImp (guard.1 ⟨i,hi,rfl⟩)
      ((child i hi t (extend input m) (rt.down (Choice.rightSmall ..))).2 fail)

theorem Room.existsBound {R : M → Prop}
    (r : Room e (someAt (high d) (conj (guardAt d) q)) b)
    (input : Input a d e) (small : le (num 5) b) (pay : le (History.beta v) b)
    (hv : Lookup e (high (S d)) (History.beta v))
    (child : ∀ i, lt i v → ClaimAt (S d) (pair i a) q (R i) b) :
    Response e (someAt (high d) (conj (guardAt d) q)) (∃ i, lt i v ∧ R i) := by
  constructor
  · rintro ⟨i,hi,ok⟩
    apply r.witness (Names.finite_dom i (num 0))
      (le_trans (le_of_lt (betaInc hi)) pay)
    intro t m rt
    have guard := (rt.down (conjLeft_lt ..)).guard small m.1.1
      (m.1.2 _ (Ne.symm (adjacent d)) _ hv)
    exact Free.Intro.both (guard.1 ⟨i,hi,rfl⟩)
      ((child i hi t (extend input m) (rt.down (conjRight_lt ..))).1 ok)
  · intro no
    apply r.noWitness
    intro x _ t m rt
    have guard := (rt.down (conjLeft_lt ..)).guard small m.1.1
      (m.1.2 _ (Ne.symm (adjacent d)) _ hv)
    by_cases ok : ∃ i, lt i v ∧ x = History.beta i
    · obtain ⟨i,hi,rfl⟩ := ok
      exact Response.negRight
        ((child i hi t (extend input m) (rt.down (conjRight_lt ..))).2 fun f => no ⟨i,hi,f⟩)
    · exact Response.negLeft (guard.2 ok)

#print axioms Room.forallBound
#print axioms Room.existsBound
end LTF.TOP3.Signs

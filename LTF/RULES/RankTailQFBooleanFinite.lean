import LTF.RULES.RankTailQFBoolean
import LTF.RULES.LiveFinite
import LTF.RULES.CheckedTables

/-! A genuinely common original support for every small query in
the Boolean-UF(QF) fragment. The two finite request codes record
semantic signs of arbitrary formulas; they are not treated as Masks.
Internal finite collection realizes them on one original persistent
support, which can be merged with any given original Live seed. -/
namespace LTF.RULES.RankTail.QFBoolean
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {cut yes no p s : M}

def Diagram (cut yes no : M) :=
  (∀ c e, mark yes c e ↔ lt (pair c e) cut ∧ Form c ∧
    Assignment.Admissible (names (num 0)) e ∧ Value c e) ∧
  (∀ c e, mark no c e ↔ lt (pair c e) cut ∧ Form c ∧
    Assignment.Admissible (names (num 0)) e ∧ ¬ Value c e)

private theorem encode {P : M → M → Prop} (predicate : Definable₂ P)
    (cut : M) (bounded : ∀ c e, P c e → lt (pair c e) cut) :
    ∃ code, lt code (pow (num 2) cut) ∧ ∀ c e, mark code c e ↔ P c e := by
  let Q := fun point : M => ∃ c e, point = pair c e ∧ P c e
  have dp : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ predicate (dt_var 1) (dt_var 0))
  obtain ⟨code,small,bits⟩ := Coded.boundedCode dp cut (by
    rintro point ⟨c,e,rfl,property⟩
    exact bounded c e property)
  refine ⟨code,small,?_⟩
  intro c e
  change bit code (pair c e) ↔ P c e
  rw [bits]
  constructor
  · rintro ⟨d,f,equal,property⟩
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    simpa only [← sameCode,← sameEnv] using property
  · exact fun property => ⟨c,e,rfl,property⟩

theorem collect (cut : M) :
    ∃ yes no, lt yes (pow (num 2) cut) ∧ lt no (pow (num 2) cut) ∧
      Diagram cut yes no := by
  have positive : Definable₂ (fun c e : M =>
      lt (pair c e) cut ∧ Form c ∧
      Assignment.Admissible (names (num 0)) e ∧ Value c e) := by
    unfold Definable₂
    exact dp_and (dp_lt (dt_pair (dt_var 0) (dt_var 1)) (dt_const cut))
      (dp_and (app₁ defined (dt_var 0))
        (dp_and (SelfInner.admittedDef (dt_const (num 0)) (dt_var 1))
          (app₂ valueDefined (dt_var 0) (dt_var 1))))
  have negative : Definable₂ (fun c e : M =>
      lt (pair c e) cut ∧ Form c ∧
      Assignment.Admissible (names (num 0)) e ∧ ¬ Value c e) := by
    unfold Definable₂
    exact dp_and (dp_lt (dt_pair (dt_var 0) (dt_var 1)) (dt_const cut))
      (dp_and (app₁ defined (dt_var 0))
        (dp_and (SelfInner.admittedDef (dt_const (num 0)) (dt_var 1))
          (dp_not (app₂ valueDefined (dt_var 0) (dt_var 1)))))
  obtain ⟨yes,smallYes,positiveBits⟩ := encode positive cut (fun _ _ property => property.1)
  obtain ⟨no,smallNo,negativeBits⟩ := encode negative cut (fun _ _ property => property.1)
  exact ⟨yes,no,smallYes,smallNo,positiveBits,negativeBits⟩

/-- All requests are realized simultaneously on one fixed support,
while the original support is literally included. This uses the
existing PA finite collection of actual Free certificates. -/
theorem Diagram.realize (diagram : Diagram cut yes no)
    (source : Stable.Live (names (num 0)) (chart selector) p s) :
    ∃ u v, Stable.Live (names (num 0)) (chart selector) u v ∧
      Free.Includes p s u v ∧
      ∀ c e, lt (pair c e) cut → Form c →
        Assignment.Admissible (names (num 0)) e →
        Free.Forces u v c e (Value c e) := by
  have pos (c e : M) (hit : mark yes c e) :
      Free.Positive (names (num 0)) (chart selector) c e := by
    have data := (diagram.1 c e).mp hit
    exact (positive_iff data.2.1 data.2.2.1).mpr data.2.2.2
  have neg (c e : M) (hit : mark no c e) :
      Free.Negative (names (num 0)) (chart selector) c e := by
    have data := (diagram.2 c e).mp hit
    exact (negative_iff data.2.1 data.2.2.1).mpr data.2.2.2
  obtain ⟨u,v,live,keep,positive,negative⟩ :=
    Stable.Finite.collectSigned source yes no pos neg
  refine ⟨u,v,live,keep,?_⟩
  intro c e small member typed
  by_cases value : Value c e
  · have hit : mark yes c e := (diagram.1 c e).mpr ⟨small,member,typed,value⟩
    intro table compatible
    exact iff_of_true ((positive c e hit table compatible).mpr trivial) value
  · have hit : mark no c e := (diagram.2 c e).mpr ⟨small,member,typed,value⟩
    intro table compatible
    exact iff_of_false ((negative c e hit table compatible).mp) value

theorem simultaneous (source : Stable.Live (names (num 0)) (chart selector) p s)
    (cut : M) :
    ∃ u v, Stable.Live (names (num 0)) (chart selector) u v ∧
      Free.Includes p s u v ∧
      ∀ c e, lt (pair c e) cut → Form c →
        Assignment.Admissible (names (num 0)) e →
        Free.Forces u v c e (Value c e) := by
  obtain ⟨yes,no,_,_,diagram⟩ := collect cut
  exact diagram.realize source

/-- Every requested value and every raw checked logical law hold
in the same local table. The support is chosen once before arbitrary
assignments and later table cutoffs; no Joint hypothesis is used. -/
theorem simultaneousChecked
    (source : Stable.Live (names (num 0)) (chart selector) p s)
    (requested : M) :
    ∃ u v, Stable.Live (names (num 0)) (chart selector) u v ∧
      Free.Includes p s u v ∧
      ∀ e cutoff, Assignment.Admissible (names (num 0)) e →
        ∃ table, CheckedTables.Family u v e cutoff table ∧
          ∀ c, lt c cutoff → lt (pair c e) requested → Form c →
            (bit table c ↔ Value c e) := by
  obtain ⟨u,v,live,keep,forced⟩ := simultaneous source requested
  refine ⟨u,v,live,keep,?_⟩
  intro e cutoff typed
  obtain ⟨table,checked⟩ := CheckedTables.inhabited live typed cutoff
  refine ⟨table,checked,?_⟩
  intro c small point member
  exact forced c e point member typed table (checked.1.atCode small)

#print axioms collect
#print axioms Diagram.realize
#print axioms simultaneous
#print axioms simultaneousChecked
end LTF.RULES.RankTail.QFBoolean

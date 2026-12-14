import LTF.TOP3.Assembly
import LTF.TOP2.TableArena

/-!
# Movement of the two ranges in a raw arena

At step n the upper level contains the range of the lower level. A
representative with exactly the old good labels as its row is used.
The raw shift sends such a representative to a representative of the
next range. This uses a single test with offsets zero and one.
-/
namespace LTF.TOP3.Bounds
open LTF.G (Arena W Level Closed)
open LTF.G.TwoLevels
open LTF.B.ArithGraph
open LTF.TOP2.TableArena (push shifted)

variable {α σ : Type} (A : Arena α σ) (D : A.Language)

abbrev world (n : Nat) := (A.level D n).World
abbrev rel (n : Nat) := (A.level D n).mem
abbrev inc (n : Nat) := (A.adjacent D n).inc
abbrev lift (n : Nat) :=
  TOP2.Quotient.makeLift (A.level D n) (A.level D (n+1)) (shifted A n)
abbrev jump (n : Nat) := (lift A D n).map

private def rawGood : Aux 5 :=
  .neg (.ex 2 (.both (.low 1 2) (.both (.mem 1 2)
    (.all 3 (.imp (.both (.low 1 3) (.mem 3 2))
      (.ex 4 (.both (.low 1 4) (.both (.mem 4 2) (.mem 4 3)))))))))

private def test : Aux 5 :=
  .all 1 (.imp (.low 1 1) (.bi (.mem 1 0) (.both (.low 0 1) rawGood)))

private theorem good_iff (n : Nat) (p : σ) (v : Fin 5 → α)
    (hv : A.cut (n+1) (v 1)) :
    holds A.edge A.cut A.test n p v rawGood ↔
      W (A.rel (n+1)) ⟨v 1,hv⟩ := by
  have raw : holds A.edge A.cut A.test n p v rawGood ↔
      ¬ ∃ s, A.cut (n+1) s ∧ A.edge (v 1) s ∧
        ∀ z, A.cut (n+1) z ∧ A.edge z s →
          ∃ w, A.cut (n+1) w ∧ A.edge w s ∧ A.edge w z := by
    simp +decide [rawGood,holds,put]
  apply raw.trans
  unfold W G.Falling
  apply not_congr
  constructor
  · rintro ⟨s,hs,e,d⟩
    refine ⟨⟨s,hs⟩,e,?_⟩
    intro z hz
    obtain ⟨w,hw,a,b⟩ := d z.val ⟨z.property,hz⟩
    exact ⟨⟨w,hw⟩,a,b⟩
  · rintro ⟨s,e,d⟩
    refine ⟨s.val,s.property,e,?_⟩
    rintro z ⟨hz,h⟩
    obtain ⟨w,a,b⟩ := d ⟨z,hz⟩ h
    exact ⟨w.val,w.property,a,b⟩

def Exact (n : Nat) (t : A.Tag (n+1)) : Prop :=
  ∀ v : A.Tag (n+1), A.rel (n+1) v t ↔ A.cut n v.val ∧ W (A.rel (n+1)) v

private theorem test_iff (n : Nat) (p : σ) (v : Fin 5 → α)
    (t : A.Tag (n+1)) (eq : v 0 = t.val) :
    holds A.edge A.cut A.test n p v test ↔ Exact A n t := by
  have diff : (0 : Fin 5) ≠ 1 := by decide
  have old (z : α) : put v 1 z 0 = t.val := by
    simp only [put,ite_eq_right diff,eq]
  change (∀ z, A.cut (n+1) z → (A.edge z (put v 1 z 0) ↔
    A.cut n z ∧ holds A.edge A.cut A.test n p (put v 1 z) rawGood)) ↔ _
  constructor
  · intro d z
    have f := d z.val z.property
    have q := good_iff A n p (put v 1 z.val)
      (show A.cut (n+1) (put v 1 z.val 1) by rw [put_same]; exact z.property)
    rw [q,old] at f
    exact f
  · intro d z hz
    have q := good_iff A n p (put v 1 z)
      (show A.cut (n+1) (put v 1 z 1) by rw [put_same]; exact hz)
    rw [q,old]
    exact d ⟨z,hz⟩

theorem nextExact {n : Nat} (t : A.Tag (n+1)) (e : Exact A n t) :
    Exact A (n+1) (push A (n+1) t) := by
  obtain ⟨p,_⟩ := A.truth
  have k := A.shift test n p (fun _ => t.val)
  exact (test_iff A (n+1) (A.j p) (A.h ∘ (fun _ => t.val))
    (push A (n+1) t) rfl).mp
    (k.mp ((test_iff A n p (fun _ => t.val) t rfl).mpr e))

theorem exactRow {n : Nat} (t : A.Tag (n+1)) (ht : W (A.rel (n+1)) t)
    (e : Exact A n t) :
    (A.adjacent D n).RangeSet ((A.level D (n+1)).cls t ht) := by
  intro Z
  constructor
  · intro h
    obtain ⟨v,hv,m,rfl⟩ := (A.level D (n+1)).mem_cls.mp h
    have a := ((e v).mp m).1
    let x : A.Tag n := ⟨v.val,a⟩
    have hx := ((A.adjacent D n).good x).mpr hv
    exact ⟨(A.level D n).cls x hx,rfl⟩
  · rintro ⟨X,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (A.level D n).rep X
    exact (A.level D (n+1)).edge ((e (A.up n x)).mpr
      ⟨x.property,((A.adjacent D n).good x).mp hx⟩)

theorem ranges (n : Nat) :
    ∃ Y : world A D (n+1), (A.adjacent D n).RangeSet Y ∧
      (A.adjacent D (n+1)).RangeSet (jump A D (n+1) Y) := by
  obtain ⟨t,ht,e,old,_,_⟩ := A.representLevel D n
  have d : Exact A n t := by
    intro v
    refine (e v).trans (and_congr ?_ Iff.rfl)
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v.val,hv⟩,Subtype.ext rfl⟩
  exact ⟨_,old,exactRow A D _ (((lift A D (n+1)).good t).mp ht)
    (nextExact A t d)⟩


/-- The value on a member of the inclusion agrees with the induced shift. -/
theorem onOld {k : Nat} {h : world A D (k+1) → world A D (k+1)}
    (raw : TOP2.TableArena.Represents A k (A.adjacent D k) h)
    (X : world A D k) : h (inc A D k X) = jump A D k X := by
  obtain ⟨x,hx,rfl⟩ := (A.level D k).rep X
  obtain ⟨y,hy,e,eq⟩ := raw x hx
  have same : y = push A k x := Subtype.ext e
  subst y
  exact eq.trans ((lift A D k).map_cls x hx).symm

/-- The inclusion and shift read the same fixed test in the upper
world on the two images of a tuple of lower parameters. -/
theorem transfer {k : Nat} {Z : world A D (k+1)}
    {h : world A D (k+1) → world A D (k+1)}
    (range : (A.adjacent D k).RangeSet Z)
    (raw : TOP2.TableArena.Represents A k (A.adjacent D k) h)
    (p : B.Fm) (θ : Nat → world A D (k+1)) (inside : ∀ i, rel A D (k+1) (θ i) Z) :
    B.Fm.Holds (rel A D (k+1)) θ p ↔
      B.Fm.Holds (rel A D (k+1)) (h ∘ θ) p := by
  have old (i : Nat) := (range (θ i)).mp (inside i)
  let v : Nat → world A D k := fun i => Classical.choose (old i)
  have up : inc A D k ∘ v = θ := funext fun i => Classical.choose_spec (old i)
  have move : jump A D k ∘ v = h ∘ θ := by
    funext i
    exact (onOld A D raw (v i)).symm.trans (congrArg h (congrFun up i))
  have src := TOP2.Quotient.inclusion A k (A.adjacent D k) p v
  have tgt := TOP2.Quotient.liftPreserves (lift A D k) (shifted A k) p v
  change _ ↔ B.Fm.Holds (rel A D (k+1)) (inc A D k ∘ v) p at src
  change _ ↔ B.Fm.Holds (rel A D (k+1)) (jump A D k ∘ v) p at tgt
  rw [up] at src
  rw [move] at tgt
  exact src.symm.trans tgt

theorem tests {k : Nat} {Z : world A D (k+1)}
    {h : world A D (k+1) → world A D (k+1)}
    (range : (A.adjacent D k).RangeSet Z)
    (raw : TOP2.TableArena.Represents A k (A.adjacent D k) h) :
    Staged.Tests (rel A D (k+1)) Z h := by
  refine ⟨TOP2.TableArena.tests A k (A.adjacent D k) range raw,
    fun v inside => (transfer A D range raw _ v inside).mp,?_⟩
  intro s j x hs hj hx
  let v (i : Nat) := if i = 0 then s else if i = 1 then j else x
  have all (i : Nat) : rel A D (k+1) (v i) Z := by
    unfold v
    split
    · exact hs
    split <;> assumption
  have moved := transfer A D range raw (entry 0 1 2 (m := 3)).body v all
  rw [holds_entry,holds_entry] at moved
  exact moved

#print axioms nextExact
#print axioms ranges
#print axioms tests
end LTF.TOP3.Bounds

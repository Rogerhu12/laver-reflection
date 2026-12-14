import LTF.H6.NaturalRead
import LTF.H6.FiniteGraph

/-!
# Arithmetic graph outputs in every PA model

The recursion index and every input are arbitrary elements of the PA
model. The only fixed set formulas used at the end are the compiler's
zero, successor, addition, multiplication and exponentiation templates.
The induction below is on a definable predicate about the actual graph.
-/
namespace LTF.SUPPLY.TranslateArithmetic
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.B.ArithGraph (Entry AtMost FiniteFunction RecGraph AddGraph MulGraph PowGraph)

variable {M : Type} [Ops M] [IsPA M] {h : M}

theorem zeroValue {z : Obj h} (e : B.IsNum rel 0 z) :
    z.val = beta (num 0) := by
  change (∀ u, ¬ rel u z) at e
  exact congrArg Subtype.val
    (Semantics.extensional (fun u => iff_of_false (e u) (Omega.zero h u)))

theorem succValue {x z : Obj h} {k : M}
    (hx : x.val = beta k) (e : B.IsSucc rel x z) :
    z.val = beta (S k) := by
  have ex : x = Omega.numeral h k := Subtype.ext hx
  rw [ex] at e
  exact congrArg Subtype.val
    (Semantics.extensional (fun u => (e u).trans ((Omega.step h k u).symm)))

theorem oneValue {z : Obj h} (e : B.IsNum rel 1 z) :
    z.val = beta (num 1) := by
  change ∃ x, B.IsNum rel 0 x ∧ B.IsSucc rel x z at e
  obtain ⟨x,hx,hz⟩ := e
  rw [numeral 0]
  exact succValue (zeroValue hx) hz

theorem numericMember {i j : M} (e : lt i j) :
    rel (Omega.numeral h i) (Omega.numeral h j) :=
  Names.comparable.mpr (.inr ⟨rfl,e⟩)

theorem numericAtMost {i j : M} (e : le i j) :
    AtMost rel (Omega.numeral h i) (Omega.numeral h j) := by
  rcases e with lt|rfl
  · exact .inl (numericMember lt)
  · exact .inr rfl

private def EntryValues (h f n : M) (F : M → M → Prop) (k : M) :=
  le k n → ∀ z, Names.domain z h →
    G.Reads Names.mem f (beta k) z → ∃ v, F k v ∧ z = beta v

private theorem doubleDef : Definable₄ (fun x y z (_ : M) =>
    G.Double Names.mem x y z) := by
  unfold Definable₄ G.Double
  repeat' first
    | apply app₂ FiniteGraph.memDef
    | apply dt_var | apply dt_const
    | apply dp_eq | apply dp_or | apply dp_iff | apply dp_all

private theorem dpDouble {n : Nat} {x y z : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (dz : DT z) :
    DP (fun e => G.Double Names.mem (x e) (y e) (z e)) :=
  app₄ doubleDef dx dy dz dz

private theorem pairDef : Definable₄ (fun x y z (_ : M) =>
    G.OP Names.mem x y z) := by
  unfold Definable₄ G.OP
  repeat' first
    | apply dpDouble
    | apply dt_var | apply dt_const
    | apply dp_and | apply dp_ex

private theorem dpPair {n : Nat} {x y z : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (dz : DT z) :
    DP (fun e => G.OP Names.mem (x e) (y e) (z e)) :=
  app₄ pairDef dx dy dz dz

private theorem readsDef : Definable₄ (fun f i z (_ : M) =>
    G.Reads Names.mem f i z) := by
  unfold Definable₄ G.Reads
  repeat' first
    | apply dpPair | apply app₂ FiniteGraph.memDef
    | apply dt_var | apply dt_const
    | apply dp_and | apply dp_ex

private theorem dpReads {n : Nat} {f i z : (Fin n → M) → M}
    (df : DT f) (di : DT i) (dz : DT z) :
    DP (fun e => G.Reads Names.mem (f e) (i e) (z e)) :=
  app₄ readsDef df di dz dz

private theorem entryValuesDef (h f n : M) {F : M → M → Prop}
    (df : Definable₂ F) : Definable (EntryValues h f n F) := by
  unfold Definable EntryValues le beta Names.ord
  repeat' first
    | apply dpReads
    | apply app₂ FiniteGraph.domainDef | apply app₂ df
    | apply dt_pair | apply dt_mul | apply dt_var | apply dt_const
    | apply dp_eq | apply dp_lt | apply dp_or | apply dp_imp
    | apply dp_all | apply dp_ex | apply dp_and

/-- A definable numerical invariant determines the last value of the
actual finite-function witness. The finite function may have nonstandard
domain, so its entries are inspected by PA induction. -/
theorem recursion {F : M → M → Prop} (df : Definable₂ F)
    {B : Obj h → Obj h → Prop} {D : Obj h → Obj h → Obj h → Prop}
    {x z : Obj h} {n : M}
    (g : RecGraph rel B D x (Omega.numeral h n) z)
    (first : ∀ u, B x u → ∃ v, F (num 0) v ∧ u.val = beta v)
    (next : ∀ k v u, F k v → D x (Omega.numeral h v) u →
      ∃ w, F (S k) w ∧ u.val = beta w) :
    ∃ v, F n v ∧ z.val = beta v := by
  obtain ⟨_,_,f,fn,start,steps,last⟩ := g
  have all : EntryValues h f.val n F n := by
    apply induction_on n (entryValuesDef h f.val n df)
    · intro _ u du ru
      let b : Obj h := ⟨u,du⟩
      have rb : Entry rel f (Omega.numeral h (num 0)) b :=
        FiniteGraph.read.mpr ru
      obtain ⟨i,a,hi,ha,hb⟩ := start
      have ei : i = Omega.numeral h (num 0) := Subtype.ext (zeroValue hi)
      rw [ei] at ha
      obtain ⟨c,_,unique⟩ := fn.2 (Omega.numeral h (num 0))
        (numericAtMost (zero_le n))
      have ba : b = a := (unique b rb).trans (unique a ha).symm
      obtain ⟨v,hv,av⟩ := first a hb
      exact ⟨v,hv,(congrArg Subtype.val ba).trans av⟩
    · intro k ih limit u du ru
      have kn : lt k n := lt_of_lt_of_le (lt_succ_self k) limit
      obtain ⟨a,ha,_⟩ := fn.2 (Omega.numeral h k) (numericAtMost (.inl kn))
      obtain ⟨v,hv,av⟩ := ih (.inl kn) a.val a.property (FiniteGraph.read.mp ha)
      have ea : a = Omega.numeral h v := Subtype.ext av
      let b : Obj h := ⟨u,du⟩
      have rb : Entry rel f (Omega.numeral h (S k)) b := FiniteGraph.read.mpr ru
      have step := steps (Omega.numeral h k) (numericMember kn)
        (Omega.numeral h (S k)) (Omega.step h k) a ha b rb
      rw [ea] at step
      exact next k v b hv step
  exact all (le_refl n) z.val z.property (FiniteGraph.read.mp last)

theorem addValue {x y z : Obj h} {a b : M}
    (hx : x.val = beta a) (hy : y.val = beta b)
    (g : AddGraph rel x y z) : z.val = beta (add a b) := by
  have ey : y = Omega.numeral h b := Subtype.ext hy
  rw [ey] at g
  have df : Definable₂ (fun k v : M => v = add a k) := by definable
  have first (u : Obj h) (eq : x = u) :
      ∃ v, v = add a (num 0) ∧ u.val = beta v := by
    refine ⟨a,(add_zero a).symm,?_⟩
    rw [← eq]
    exact hx
  have next (k v : M) (u : Obj h) (eq : v = add a k)
      (step : B.IsSucc rel (Omega.numeral h v) u) :
      ∃ w, w = add a (S k) ∧ u.val = beta w := by
    exact ⟨S v,by rw [eq,add_succ],succValue rfl step⟩
  obtain ⟨v,hv,hz⟩ := recursion df g first next
  exact hz.trans (congrArg beta hv)

theorem mulValue {x y z : Obj h} {a b : M}
    (hx : x.val = beta a) (hy : y.val = beta b)
    (g : MulGraph rel x y z) : z.val = beta (mul a b) := by
  have ey : y = Omega.numeral h b := Subtype.ext hy
  rw [ey] at g
  have df : Definable₂ (fun k v : M => v = mul a k) := by definable
  have first (u : Obj h) (eq : B.IsNum rel 0 u) :
      ∃ v, v = mul a (num 0) ∧ u.val = beta v :=
    ⟨num 0,(mul_zero a).symm,zeroValue eq⟩
  have next (k v : M) (u : Obj h) (eq : v = mul a k)
      (step : AddGraph rel (Omega.numeral h v) x u) :
      ∃ w, w = mul a (S k) ∧ u.val = beta w := by
    exact ⟨add v a,by rw [eq,mul_succ],addValue rfl hx step⟩
  obtain ⟨v,hv,hz⟩ := recursion df g first next
  exact hz.trans (congrArg beta hv)

theorem powValue {x y z : Obj h} {a b : M}
    (hx : x.val = beta a) (hy : y.val = beta b)
    (g : PowGraph rel x y z) : z.val = beta (pow a b) := by
  have ey : y = Omega.numeral h b := Subtype.ext hy
  rw [ey] at g
  have df : Definable₂ (fun k v : M => v = pow a k) := by definable
  have first (u : Obj h) (eq : B.IsNum rel 1 u) :
      ∃ v, v = pow a (num 0) ∧ u.val = beta v :=
    ⟨num 1,(pow_zero a).symm,oneValue eq⟩
  have next (k v : M) (u : Obj h) (eq : v = pow a k)
      (step : MulGraph rel (Omega.numeral h v) x u) :
      ∃ w, w = pow a (S k) ∧ u.val = beta w := by
    exact ⟨mul v a,by rw [eq,pow_succ],mulValue rfl hx step⟩
  obtain ⟨v,hv,hz⟩ := recursion df g first next
  exact hz.trans (congrArg beta hv)

open H6.Binders (Pos)
open H6.Assignment (Admissible)
open H6.Diagonal (Lookup)
open H6.Tower (names)

theorem positiveAddition {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (yes : Pos (num (B.ArithGraph.addition (j := 3) 0 1 2).body.code) e) :
    z = beta (add a b) := by
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (H6.Free.Sound.soundBoth
    (B.ArithGraph.addition (j := 3) 0 1 2).body matchE).1 yes
  rw [B.ArithGraph.holds_addition] at g
  exact (H6.Diagonal.unique hz (matchE 2)).trans
    (addValue ((H6.Diagonal.unique hx (matchE 0)).symm.trans ex)
      ((H6.Diagonal.unique hy (matchE 1)).symm.trans ey) g)

theorem positiveMultiplication {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (yes : Pos (num (B.ArithGraph.multiplication (j := 3) 0 1 2).body.code) e) :
    z = beta (mul a b) := by
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (H6.Free.Sound.soundBoth
    (B.ArithGraph.multiplication (j := 3) 0 1 2).body matchE).1 yes
  rw [B.ArithGraph.holds_multiplication] at g
  exact (H6.Diagonal.unique hz (matchE 2)).trans
    (mulValue ((H6.Diagonal.unique hx (matchE 0)).symm.trans ex)
      ((H6.Diagonal.unique hy (matchE 1)).symm.trans ey) g)

theorem positiveExponentiation {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (yes : Pos (num (B.ArithGraph.exponentiation (j := 3) 0 1 2).body.code) e) :
    z = beta (pow a b) := by
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (H6.Free.Sound.soundBoth
    (B.ArithGraph.exponentiation (j := 3) 0 1 2).body matchE).1 yes
  rw [B.ArithGraph.holds_exponentiation] at g
  exact (H6.Diagonal.unique hz (matchE 2)).trans
    (powValue ((H6.Diagonal.unique hx (matchE 0)).symm.trans ex)
      ((H6.Diagonal.unique hy (matchE 1)).symm.trans ey) g)

#print axioms recursion
#print axioms addValue
#print axioms mulValue
#print axioms powValue
#print axioms positiveAddition
#print axioms positiveMultiplication
#print axioms positiveExponentiation

end LTF.SUPPLY.TranslateArithmetic

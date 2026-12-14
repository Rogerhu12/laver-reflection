import LTF.H6.Tuples
import LTF.H6.TableWidth

/-!
# Every positive internal width needs an unbounded truth row

A map from a finite ordinal is forced into a finite name. This
is proved by inspecting the four constructors, including a domain
argument for the possible infinite graph. It supplies a bound on
the values of assignments at arbitrary internal widths.
-/
namespace LTF.H6.Atomic
open LTF.A.Model
open LTF.B.ArithGraph (Pair Entry)
open LTF.H6.FiniteGraph (FiniteName FunctionOn Maps)
open LTF.H6.Names (mem domain ord)
variable {M : Type} [Ops M] [IsPA M] {h n : M} {V f T p : Obj h}

theorem finiteFunction (g : FunctionOn rel f (Omega.numeral h n)) :
    FiniteName f.val := by
  have shape (w : Obj h) (hw : rel w f) : ∃ i x, Pair rel w i x := by
    obtain ⟨i,x,_,p⟩ := g.1 w hw
    exact ⟨i,x,p⟩
  have nz := noZero shape
  change mem (ord (num 0) (num 0)) f.val → False at nz
  rcases Names.inspect f.property with ⟨i,k,e,_⟩|⟨i,e,_⟩|⟨s,e,_,_⟩|⟨j,e,_⟩
  · rcases zero_le i with hi|hi
    · rw [e] at nz
      exact (nz (Names.comparable.mpr (.inl hi))).elim
    · exact .inl ⟨k,hi.symm ▸ e⟩
  · rw [e] at nz
    exact (nz (Names.mem_bound.mpr (Names.finite_dom _ _))).elim
  · exact .inr ⟨s,e⟩
  · let z := Omega.numeral h n
    have fixed : Names.target z.val z.val := by
      apply Names.fixes
      exact Names.comparable.mpr (.inl (zero_lt_succ _))
    have read : Entry rel f z z := by
      apply FiniteGraph.read.mpr
      rw [e]
      exact Names.graph_eq.mpr ⟨Names.finite_dom _ _,fixed⟩
    obtain ⟨w,hw,p⟩ := read
    obtain ⟨i,x,hi,q⟩ := g.1 w hw
    have eq := G.op_unique (r := rel) (x := z) (y := z) (a := i) (b := x) (p := w) p q
    rw [← eq.1] at hi
    exact (Names.irrefl_ord (num 0) n hi).elim

theorem rangeBound (g : FunctionOn rel f (Omega.numeral h n))
    {x y : Obj h} (read : Entry rel f x y) : lt y.val f.val :=
  (FiniteGraph.read_lt (finiteFunction g) read).2

theorem tallRow (test : Table rel (Omega.numeral h n) V T)
    (contains : ∀ b, rel (Omega.numeral h b) V)
    {k : M} (hk : lt k n)
    (code : Node rel 0 p (Omega.numeral h k) (Omega.numeral h k)) :
    Unbounded T p := by
  intro b
  let x := Omega.numeral h b
  obtain ⟨s,g,read,_⟩ := placed hk hk (contains b) (contains b) (fun _ => rfl)
  have inK : rel (Omega.numeral h k) (Omega.numeral h n) :=
    (Run.below ..).mpr ⟨k,hk,rfl⟩
  have yes : Entry rel T p s :=
    (evaluate (test s g).1 (single g.1) inK inK code read read).mpr rfl
  have bx : lt b x.val := snd_lt_pair _ _
  exact ⟨s,yes,lt_trans bx (rangeBound g.1 read)⟩

theorem allWidths {m : Nat} {θ : Nat → Obj h} (N X F A : Fin m)
    (en : θ N = Omega.numeral h n) (pos : lt (num 0) n)
    (contains : ∀ b, rel (Omega.numeral h b) (θ X)) :
    ¬ B.Fm.Holds rel θ (B.EmbeddingFormula.tarski N X F A).body := by
  intro ht
  have test := from_tarski _ _ _ _ ht
  rw [en] at test
  let i := Omega.numeral h (num 0)
  obtain ⟨p,code⟩ := makeNode i i (k := 0) (t := i) (Omega.zero h)
  exact nonrepresentable (pairOnly _ _ _ _ ht) (tallRow test contains pos code)

#print axioms finiteFunction
#print axioms tallRow
#print axioms allWidths
end LTF.H6.Atomic

import LTF.TOP2.BranchGrowInfinity
import LTF.TOP2.BranchPrograms

/-!
# A larger limit ordinal from a represented well order

Collect values of the successor graph on an inductive set, then
keep exactly the outputs at internal natural numbers. Their union
is well founded because each of its members lies in one of them.
All quantifiers over numbers use the original internal test.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph (InOmega)
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop} {a U : α}

theorem success (rows : G.Rows r)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (asymm : ∀ {x y}, r x y → ¬ r y x)
    (cut : B.Valid r (B.ZAx.sep succeed.body).form)
    (ind : Inductive r U) (ord : Regular r a) :
    ∀ n, InOmega r n → Successful r a n := by
  obtain ⟨D,row⟩ := separate (p := succeed.body) cut (fun _ => a) U
  have part (x) : r x D ↔ r x U ∧ Successful r a x :=
    (row x).trans (and_congr Iff.rfl (atSucceed (r := r) (θ := setAt (fun _ => a) 0 x)))
  intro n hn
  suffices h : r n D from ((part n).mp h).2
  apply naturalMember hn
  · intro x e
    exact (part x).mpr ⟨ind.1 x e,start rows ord e⟩
  intro x hx y s
  obtain ⟨xu,ok⟩ := (part x).mp hx
  exact (part y).mpr ⟨ind.2 x xu y s,ok.next rows extn asymm s⟩

private theorem range (ind : Inductive r U)
    (col : Collects r run) (cut : B.Valid r (B.ZAx.sep reached.body).form)
    (good : ∀ n, InOmega r n → Successful r a n) :
    G.Row r (fun y => ∃ n, InOmega r n ∧ Tick r a n y) := by
  let θ := fun _ : Nat => a
  have test (n y : α) : Holds r (setAt (setAt θ 0 n) 1 y) run ↔ Tick r a n y :=
    holdsTick (r := r) (θ := setAt (setAt θ 0 n) 1 y) (m := 3) 2 0 1
  obtain ⟨B,wit⟩ := col θ U
  obtain ⟨C,row⟩ := separate (p := reached.body) cut θ B
  refine ⟨C,fun y => (row y).trans ?_⟩
  have atY : Holds r (setAt θ 0 y) reached.body ↔ ∃ n, InOmega r n ∧ Tick r a n y :=
    atReached (r := r) (θ := setAt θ 0 y)
  change (r y B ∧ Holds r (setAt θ 0 y) reached.body) ↔ ∃ n, InOmega r n ∧ Tick r a n y
  rw [atY]
  refine ⟨And.right,?_⟩
  rintro ⟨n,hn,h⟩
  obtain ⟨z,hz,q⟩ := wit n y (naturalAt ind hn) ((test n y).mpr h)
  obtain ⟨u,_,_,one⟩ := good n hn
  have eq := (one z ((test n z).mp q)).trans (one y h).symm
  exact ⟨eq ▸ hz,n,hn,h⟩

theorem extend (rows : G.Rows r)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (asymm : ∀ {x y}, r x y → ¬ r y x)
    (dif : B.Valid r (B.ZAx.sep (.neg (.mem 0 1))).form)
    (flat : B.Valid r (B.ZAx.sep Bill.flatten).form)
    (col : Collects r run) (step : B.Valid r (B.ZAx.sep succeed.body).form)
    (values : B.Valid r (B.ZAx.sep reached.body).form) (ind : Inductive r U)
    {e : α} (empty : ∀ x, ¬ r x e) (ord : Regular r a) :
    ∃ l, G.Limit r l ∧ G.W r l ∧ r a l := by
  have good := success rows extn asymm step ind ord
  obtain ⟨C,row⟩ := range ind col values good
  obtain ⟨l,un⟩ := Bill.flattenAt rows.cover flat C
  have reg (x) (hx : r x C) : Regular r x := by
    obtain ⟨n,hn,p⟩ := (row x).mp hx
    obtain ⟨y,_,h,one⟩ := good n hn
    exact (one x p).symm ▸ h
  have incl (x) (hx : r x C) : r x l := by
    obtain ⟨n,hn,p⟩ := (row x).mp hx
    obtain ⟨m,s⟩ := TOP3.Critical.adjoin rows n n
    obtain ⟨y,t⟩ := TOP3.Critical.adjoin rows x x
    exact (un x).mpr ⟨y,(row y).mpr ⟨m,nextAt hn s,p.next rows s t⟩,(t x).mpr (.inr rfl)⟩
  have al : r a l := by
    obtain ⟨y,k,_⟩ := good e (zeroAt empty)
    have eq := k.zero empty
    exact eq ▸ incl y ((row y).mpr ⟨e,zeroAt empty,k⟩)
  have sub (x) (hx : r x l) : Regular r x := by
    obtain ⟨y,hy,xy⟩ := (un x).mp hx
    exact ⟨(reg y hy).1.down xy,(reg y hy).2.down xy rows⟩
  refine ⟨l,⟨⟨?_,fun x hx => (sub x hx).1.1,?_⟩,fun no => no a al,?_⟩,
    G.W.up (fun x hx => (sub x hx).2),al⟩
  · intro x hx z zx
    obtain ⟨y,hy,xy⟩ := (un x).mp hx
    exact (un z).mpr ⟨y,hy,(reg y hy).1.1 x xy z zx⟩
  · exact fun x y hx hy => Grow.compare rows dif extn (sub x hx) (sub y hy)
  intro x hx
  obtain ⟨y,hy,xy⟩ := (un x).mp hx
  exact ⟨y,incl y hy,xy⟩

#print axioms success
#print axioms extend
end LTF.TOP2.Branch.Grow

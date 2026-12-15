import LTF.TOP2.Assignments
import LTF.TOP2.LanguageComprehension
import LTF.G.Derive
import LTF.G.Graph
import LTF.G.Interpret
import LTF.G.ZF

/-!
# Separation and changes of assignment on the quotient

Translate a fixed B formula back to the raw level. Parameters may be
arbitrary objects of the quotient. Every binder uses the well-founded
representatives and every atomic equality uses similarity. This gives
the separation scheme on the quotient from raw pure comprehension.
-/
namespace LTF.TOP2.Quotient
open LTF.G (Var Pure W Sim RepresentsMem)
open LTF.B.Fm (Holds setAt)
variable {α Γ : Type} {r : α → α → Prop}

/-- The reverse translation only traverses the fixed test. Its
parameters may themselves be internal formulas or assignments. -/
def raw (r : α → α → Prop) (σ : Nat → α) : B.Fm → Prop
  | .eq x y => Sim r (σ x) (σ y)
  | .mem x y => RepresentsMem r (σ x) (σ y)
  | .neg p => ¬ raw r σ p
  | .imp p q => raw r σ p → raw r σ q
  | .all x p => ∀ z, W r z → raw r (setAt σ x z) p

theorem pureW {x : Γ → α} (hx : Var id x) : Pure r id (fun u => W r (x u)) := by
  unfold W G.Falling
  apply Pure.neg
  apply Pure.ex
  apply Pure.both
  · exact .mem (.wk hx) .top
  apply Pure.all
  apply Pure.imp
  · exact .mem .top (.wk .top)
  apply Pure.ex
  exact .both (.mem .top (.wk (.wk .top))) (.mem .top (.wk .top))

theorem pureMem {x y : Γ → α} (hx : Var id x) (hy : Var id y) :
    Pure r id (fun u => RepresentsMem r (x u) (y u)) := by
  unfold RepresentsMem
  apply Pure.ex
  exact .both (.mem .top (.wk hy)) (Pure.sim .top (.wk hx))

theorem pureRaw (p : B.Fm) (v : Γ → Nat → α)
    (hv : ∀ i, Var id (fun z => v z i)) :
    Pure r id (fun z => raw r (v z) p) := by
  induction p generalizing Γ with
  | eq x y => exact Pure.sim (hv x) (hv y)
  | mem x y => exact pureMem (hv x) (hv y)
  | neg p ih => exact .neg (ih v hv)
  | imp p q ih jh => exact .imp (ih v hv) (jh v hv)
  | all x p ih =>
    change Pure r id (fun z => ∀ u, W r u → raw r (setAt (v z) x u) p)
    apply Pure.all
    apply Pure.imp
    · exact pureW .top
    apply ih (fun z : α × Γ => setAt (v z.2) x z.1)
    intro i
    by_cases e : i = x
    · simp only [setAt,ite_eq_left e]
      exact .top
    · simp only [setAt,ite_eq_right e]
      exact .wk (hv i)

variable (L : G.Level r)

def Names (σ : Nat → α) (θ : Nat → L.World) :=
  ∀ i, ∃ h : W r (σ i), L.cls (σ i) h = θ i

theorem represent (θ : Nat → L.World) : ∃ σ, Names L σ θ :=
  ⟨fun i => Classical.choose (L.rep (θ i)),fun i => Classical.choose_spec (L.rep (θ i))⟩

variable {σ : Nat → α} {θ : Nat → L.World}

theorem rebind (h : Names L σ θ) (k : Nat) (x : α) (hx : W r x) :
    Names L (setAt σ k x) (setAt θ k (L.cls x hx)) := by
  intro i
  by_cases e : i = k
  · simpa only [setAt,ite_eq_left e] using
      (show ∃ h : W r x, L.cls x h = L.cls x hx from ⟨hx,rfl⟩)
  · simp only [setAt,ite_eq_right e]
    exact h i

theorem raw_iff (p : B.Fm) (h : Names L σ θ) :
    raw r σ p ↔ Holds L.mem θ p := by
  induction p generalizing σ θ with
  | eq x y =>
    obtain ⟨hx,ex⟩ := h x
    obtain ⟨hy,ey⟩ := h y
    rw [raw,Holds,← ex,← ey]
    exact L.eq_cls.symm
  | mem x y =>
    obtain ⟨hx,ex⟩ := h x
    obtain ⟨hy,ey⟩ := h y
    rw [raw,Holds,← ex,← ey]
    exact L.representsMem
  | neg p ih => exact not_congr (ih h)
  | imp p q ih jh => exact imp_congr (ih h) (jh h)
  | all k p ih =>
    constructor
    · intro f X
      obtain ⟨x,hx,rfl⟩ := L.rep X
      exact (ih (rebind L h k x hx)).mp (f x hx)
    · intro f x hx
      exact (ih (rebind L h k x hx)).mpr (f _)

/-- The well-founded representatives satisfying a fixed formula form
a raw slice, with parameters represented in the very same level. -/
theorem pullSlice (C : G.Comprehension r) (p : B.Fm) (θ : Nat → L.World) (k : Nat) :
    G.Slice r (L.Pull (fun X => Holds L.mem (setAt θ k X) p)) := by
  obtain ⟨σ,hσ⟩ := represent L θ
  have d : Pure r id (fun x => W r x ∧ raw r (setAt σ k x) p) := by
    apply Pure.both (Pure.good _)
    apply pureRaw p (fun x => setAt σ k x)
    intro i
    by_cases e : i = k
    · simp only [setAt,ite_eq_left e]
      exact .root
    · simp only [setAt,ite_eq_right e]
      exact .param (σ i)
  intro b
  obtain ⟨t,ht⟩ := C _ d b
  refine ⟨t,fun x => (ht x).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨hx,v⟩
    exact ⟨hx,(raw_iff L p (rebind L hσ k x hx)).mp v⟩
  · rintro ⟨hx,v⟩
    exact ⟨hx,(raw_iff L p (rebind L hσ k x hx)).mpr v⟩

/-- Any free variable can be the coordinate of separation. -/
theorem formulaSlice (C : G.Comprehension r) (p : B.Fm) (θ : Nat → L.World) (k : Nat) :
    G.Slice L.mem (fun X => Holds L.mem (setAt θ k X) p) :=
  L.separate (P := fun X => Holds L.mem (setAt θ k X) p) (pullSlice L C p θ k)

theorem foundation (C : G.Comprehension r) (X : L.World) (ne : ∃ Z, L.mem Z X) :
    ∃ Y, L.mem Y X ∧ ∀ Z, L.mem Z Y → ¬ L.mem Z X :=
  L.foundation X (pullSlice L C (.mem 0 1) (fun _ => X) 0) ne

section Separation
open LTF.B.ZFHelpers

private theorem bindValid {p : B.Fm} (v : B.Valid r p) (k : Nat) :
    B.Valid r (bindBelow p k) := by
  induction k with
  | zero => exact v
  | succ k ih =>
    intro θ
    rw [bindBelow]
    split
    · exact fun x => ih (setAt θ k x)
    · exact ih θ

/-- The closure and the two temporary variables are those of the
original pure set axiom. No restriction is placed on the other names. -/
theorem rawValidOfSlices (p : B.Fm)
    (slices : ∀ θ, G.Slice r (fun X => Holds r (setAt θ 0 X) p)) :
    B.Valid r (B.ZAx.sep p).form := by
  change B.Valid r (bindBelow (separation p) (span (separation p)))
  apply bindValid
  intro θ
  let a := span p + 2
  let b := a + 1
  change ∀ D : α, Holds r (setAt θ a D) (exF b
    (.all 0 (iffF (.mem 0 b) (andF (.mem 0 a) p))))
  intro D
  obtain ⟨Y,row⟩ := slices θ D
  rw [B.holds_exF]
  refine ⟨Y,?_⟩
  intro x
  let τ := setAt (setAt θ a D) b Y
  change Holds r (setAt τ 0 x) (iffF (.mem 0 b) (andF (.mem 0 a) p))
  rw [B.holds_iffF,B.holds_andF]
  have ha : a ≠ 0 := by unfold a; omega
  have hb : b ≠ 0 := by unfold b; omega
  have hab : a ≠ b := by unfold b; omega
  have d : setAt τ 0 x a = D := by simp [τ,setAt,ha,hab]
  have f : setAt τ 0 x b = Y := by simp [τ,setAt,hb]
  change r x (setAt τ 0 x b) ↔
    r x (setAt τ 0 x a) ∧ Holds r (setAt τ 0 x) p
  rw [d,f]
  refine (row x).trans (and_congr Iff.rfl (B.Fm.holds_congr p ?_))
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [above ge] at hi
    contradiction
  have ia : i ≠ a := by unfold a; omega
  have ib : i ≠ b := by unfold b a; omega
  simp only [τ,setAt,ite_eq_right ib,ite_eq_right ia]

theorem validOfSlices (p : B.Fm)
    (slices : ∀ θ, G.Slice L.mem (fun X => Holds L.mem (setAt θ 0 X) p)) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  rawValidOfSlices (r := L.mem) p slices

theorem separationValid (C : G.Comprehension r) (p : B.Fm) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  validOfSlices L p (fun θ => formulaSlice L C p θ 0)

end Separation

/-- A raw bound need not itself be well founded. Trim its elements by
the first-order well-foundedness test before taking the quotient. -/
private theorem filteredGood (cut : G.Slice r (W r)) (b : α) :
    ∃ D : L.World, ∀ X, L.mem X D ↔
      ∃ x, ∃ hx : W r x, r x b ∧ L.cls x hx = X := by
  obtain ⟨d,hd⟩ := cut b
  have wd : W r d := G.W.up (fun x e => ((hd x).mp e).2)
  refine ⟨L.cls d wd,fun X => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨x,hx,g,eq⟩ := L.mem_cls.mp e
    exact ⟨x,hx,((hd x).mp g).1,eq⟩
  · rintro ⟨x,hx,g,eq⟩
    exact L.mem_cls.mpr ⟨x,hx,(hd x).mpr ⟨g,hx⟩,eq⟩

private theorem joinGood (cut : G.Slice r (W r)) (X Y : L.World) :
    G.Row L.mem (fun U => L.mem U X ∨ L.mem U Y) := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  obtain ⟨d,hd⟩ := L.join x y
  obtain ⟨D,hD⟩ := filteredGood L cut d
  refine ⟨D,fun U => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨u,hu,g,rfl⟩ := (hD U).mp e
    rcases (hd u).mp g with ux|uy
    · exact .inl (L.edge ux)
    · exact .inr (L.edge uy)
  · rintro (e|e)
    · obtain ⟨u,hu,g,q⟩ := L.mem_cls.mp e
      exact (hD U).mpr ⟨u,hu,(hd u).mpr (.inl g),q⟩
    · obtain ⟨u,hu,g,q⟩ := L.mem_cls.mp e
      exact (hD U).mpr ⟨u,hu,(hd u).mpr (.inr g),q⟩

private theorem coverGood (cut : G.Slice r (W r)) (X : L.World) :
    ∃ D, L.mem X D ∧ G.Closed L.mem D := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨d,xd,tr⟩ := L.cover x
  obtain ⟨D,hD⟩ := filteredGood L cut d
  refine ⟨D,(hD _).mpr ⟨x,hx,xd,rfl⟩,?_⟩
  intro U e V g
  obtain ⟨u,hu,ud,rfl⟩ := (hD U).mp e
  obtain ⟨v,hv,vu,q⟩ := L.mem_cls.mp g
  exact (hD V).mpr ⟨v,hv,tr u ud v vu,q⟩

private theorem boxGood (cut : G.Slice r (W r)) (T : L.World) :
    ∃ D, ∀ X Y, L.mem X T → L.mem Y T → ∃ P, L.mem P D ∧ G.OP L.mem X Y P := by
  obtain ⟨t,ht,rfl⟩ := L.rep T
  obtain ⟨d,hd⟩ := L.box t
  obtain ⟨D,hD⟩ := filteredGood L cut d
  refine ⟨D,?_⟩
  intro X Y e f
  obtain ⟨x,hx,xt,rfl⟩ := L.mem_cls.mp e
  obtain ⟨y,hy,yt,rfl⟩ := L.mem_cls.mp f
  obtain ⟨p,pd,g⟩ := hd x y xt yt
  obtain ⟨hp,o⟩ := L.projectPair hx hy g
  exact ⟨L.cls p hp,(hD _).mpr ⟨p,hp,pd,rfl⟩,o⟩

theorem rowsOfGood (cut : G.Slice r (W r)) : G.Rows L.mem :=
  ⟨L.pairing,joinGood L cut,coverGood L cut,boxGood L cut⟩

theorem filtered (C : G.Comprehension r) (b : α) :
    ∃ D : L.World, ∀ X, L.mem X D ↔
      ∃ x, ∃ hx : W r x, r x b ∧ L.cls x hx = X :=
  filteredGood L (C _ (Pure.good _)) b

theorem join (C : G.Comprehension r) (X Y : L.World) :
    G.Row L.mem (fun U => L.mem U X ∨ L.mem U Y) :=
  joinGood L (C _ (Pure.good _)) X Y

theorem cover (C : G.Comprehension r) (X : L.World) :
    ∃ D, L.mem X D ∧ G.Closed L.mem D :=
  coverGood L (C _ (Pure.good _)) X

theorem box (C : G.Comprehension r) (T : L.World) :
    ∃ D, ∀ X Y, L.mem X T → L.mem Y T → ∃ P, L.mem P D ∧ G.OP L.mem X Y P :=
  boxGood L (C _ (Pure.good _)) T

theorem rows (C : G.Comprehension r) : G.Rows L.mem :=
  ⟨L.pairing,join L C,cover L C,box L C⟩

theorem erase (C : G.Comprehension r) (s x : L.World) :
    G.Row L.mem (fun w => L.mem w s ∧ w ≠ x) :=
  formulaSlice L C (.neg (.eq 0 1)) (fun _ => x) 0 s

theorem update (C : G.Comprehension r) {s n V i y : L.World}
    (src : H6.FiniteGraph.Maps L.mem s n V) (hi : L.mem i n) (hy : L.mem y V) :
    ∃ t, Update.IsUpdate L.mem n V s i y t :=
  Update.of_rows (fun {_ _} h => L.extensional h) (rows L C) (erase L C s) src hi hy

theorem updates (C : G.Comprehension r) {m : Nat} (θ : Nat → L.World) (n V : Fin m) :
    Holds L.mem θ (Update.test n V).body :=
  Update.test_of_updates n V (fun {_ _} h => L.extensional h)
    (fun _ src _ hi _ hy => update L C src hi hy)

/-- Use the actual graph formula as a matrix with its two parameters. -/
theorem mapsSlice (C : G.Comprehension r) (n V : L.World) :
    G.Slice L.mem (fun s => H6.FiniteGraph.Maps L.mem s n V) :=
  mapsSliceOfSeparation (separationValid L C _) n V

theorem assignments (C : G.Comprehension r)
    (powers : ∀ D, G.Row L.mem (fun s => H6.Rank.SubsetOf L.mem s D))
    (n V : L.World) : G.Row L.mem (fun s => H6.FiniteGraph.Maps L.mem s n V) :=
  Assignments.ofRows (fun {_ _} h => L.extensional h) (rows L C) powers
    (mapsSlice L C n V)

#print axioms formulaSlice
#print axioms foundation
#print axioms separationValid
#print axioms rows
#print axioms updates
#print axioms assignments

end LTF.TOP2.Quotient

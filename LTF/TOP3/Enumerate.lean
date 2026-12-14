import LTF.TOP3.Separator
import LTF.G.Numerals
import LTF.H6.AgreementAtoms

/-! A finite slot assignment can be represented in any interpretation
with an empty object and adjunction. This module is only for extracting
individual formulas from the already supplied table agreement. -/
namespace LTF.TOP3.Enumerate
open LTF.B.ArithGraph (Entry InOmega)
open LTF.G.Numerals (Kit)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Tagged Node single)
open LTF.TOP3.Separator (Obj Inside)
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop} (K : Kit r) {n i : Nat} {V s : α}

theorem numeral (k : Nat) : B.IsNum r k (K.num k) := by
  induction k with
  | zero => exact K.empty
  | succ n ih => exact ⟨K.num n,ih,K.mem_put _ _⟩

theorem natural (k : Nat) : InOmega r (K.num k) := by
  apply (Critical.natural _).mpr
  intro A zero succ
  induction k with
  | zero => exact zero _ K.empty
  | succ n ih => exact succ _ ih _ (K.mem_put _ _)

theorem low (hi : i < n) : r (K.num i) (K.num n) :=
  (K.mem_num n _).mpr ⟨i,hi,rfl⟩

def depth : B.Fm → Nat
  | .eq x y => max x y + 1
  | .mem x y => max x y + 1
  | .neg p => depth p
  | .imp p q => max (depth p) (depth q)
  | .all i p => max (i+1) (depth p)

def tag (k : Nat) (a : α) := K.pair (K.num k) a
def node (k : Nat) (a b : α) := tag K k (K.pair a b)

theorem tagged (k : Nat) (a : α) : Tagged r k (tag K k a) a :=
  ⟨K.num k,numeral K k,K.pair_ok _ _⟩

theorem binary (k : Nat) (a b : α) : Node r k (node K k a b) a b :=
  ⟨_,K.pair_ok _ _,tagged K k _⟩

def encode : B.Fm → α
  | .eq x y => node K 0 (K.num x) (K.num y)
  | .mem x y => node K 1 (K.num x) (K.num y)
  | .neg p => tag K 2 (encode p)
  | .imp p q => node K 3 (encode p) (encode q)
  | .all i p => node K 4 (K.num i) (encode p)

/-- The assignment only records digits below n. -/
structure Lists (n : Nat) (θ : Nat → Obj r V) (s : α) : Prop where
  maps : Maps r s (K.num n) V
  atIndex : ∀ i, i < n → Entry r s (K.num i) (θ i).val

def graph (n : Nat) (θ : Nat → Obj r V) := K.graph (fun i => (θ i).val) n

theorem listed (n : Nat) (θ : Nat → Obj r V) : Lists K n θ (graph K n θ) := by
  let u := fun i => (θ i).val
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := (K.mem_graph u n p).mp hp
    exact ⟨K.num j,u j,low K hj,K.pair_ok _ _⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := (K.mem_num n x).mp hx
    exact ⟨u j,(K.lookup u n j hj _).mpr rfl,fun _ h =>
      ((K.lookup u n j hj _).mp h).symm⟩
  · rintro x y ⟨p,hp,eq⟩
    obtain ⟨j,_,rfl⟩ := (K.mem_graph u n p).mp hp
    have e : y = u j := (G.op_unique (r := r) (x := x) (y := y)
      (p := K.pair (K.num j) (u j)) (a := K.num j) (b := u j) eq (K.pair_ok _ _)).2
    rw [e]
    exact (θ j).property
  · intro j hj
    exact (K.lookup u n j hj _).mpr rfl

variable {K} {θ : Nat → Obj r V}

theorem Lists.off (h : Lists K n θ s) (i : Nat) (x : Obj r V) :
    ∀ j y, j ≠ K.num i ∧ Entry r s j y →
      Entry r (graph K n (setAt θ i x)) j y := by
  rintro j y ⟨away,⟨p,hp,d⟩⟩
  obtain ⟨k,b,inDom,repr⟩ := h.maps.1.1 _ hp
  have eq : j = k := (G.op_unique (r := r) (x := j) (y := y)
    (a := k) (b := b) (p := p) d repr).1
  obtain ⟨l,hl,e⟩ := (K.mem_num n _).mp (eq.symm ▸ inDom : r j (K.num n))
  clear eq
  subst j
  have ne : l ≠ i := fun same => away (congrArg K.num same)
  have hy := single h.maps.1 _ _ _ (show Entry r s (K.num l) y from ⟨p,hp,d⟩)
    (h.atIndex l hl)
  rw [hy]
  have read := (listed K n (setAt θ i x)).atIndex l hl
  simpa only [setAt,if_neg ne] using read

theorem Lists.update {t : α} (h : Lists K n θ s) (hi : i < n)
    (ok : Maps r t (K.num n) V)
    (off : ∀ j y, j ≠ K.num i ∧ Entry r s j y → Entry r t j y) :
    ∃ x : Obj r V, Lists K n (setAt θ i x) t := by
  obtain ⟨y,entry,_⟩ := ok.1.2 _ (low K hi)
  let x : Obj r V := ⟨y,ok.2 _ _ entry⟩
  refine ⟨x,ok,?_⟩
  intro j hj
  by_cases same : j = i
  · subst j
    rw [setAt, if_pos (rfl : i = i)]
    exact entry
  · have atj := off _ _ ⟨fun e => same (K.num_inj e),h.atIndex j hj⟩
    simpa only [setAt,if_neg same] using atj

#print axioms listed
#print axioms Lists.update
end LTF.TOP3.Enumerate

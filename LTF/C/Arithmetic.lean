import LTF.C.Global

/-!
# Arithmetic graphs on the finite ordinals

The same computation predicate is used three times. The witness is a set
function on the successor of the second input. Its graph uses pairs of finite ordinals only. A graph satisfying
the clauses has exactly the prescribed values, by induction on the index.
-/
namespace LTF.C.World
variable {U : Type} (W : World U)

def IterGraph (base : U → U → Prop) (step : U → U → U → Prop) (x y z : U) :=
  ∃ o, o = W.omega ∧ W.mem x o ∧ W.mem y o ∧ W.mem z o ∧
  ∃ n, n = W.succ y ∧
  ∃ G, W.SetFun n o G ∧ W.cell G y z ∧
  (∃ t, W.mem t n ∧ t = W.empty ∧ ∃ v, W.mem v o ∧ W.cell G t v ∧ base x v) ∧
  (∀ i, W.mem i y → ∃ j, W.mem j n ∧ j = W.succ i ∧
    ∃ u, W.mem u o ∧ ∃ v, W.mem v o ∧ W.cell G i u ∧ W.cell G j v ∧ step x u v)

def NumGraph (op : Nat → Nat → Nat) (x y z : U) :=
  ∃ a b : Nat, x = W.num a ∧ y = W.num b ∧ z = W.num (op a b)

theorem numGraph_iff (op : Nat → Nat → Nat) (a b : Nat) (z : U) :
    W.NumGraph op (W.num a) (W.num b) z ↔ z = W.num (op a b) := by
  constructor
  · rintro ⟨i,j,e,d,h⟩
    rw [W.num_eq e,W.num_eq d]
    exact h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

theorem iter_iff {x y z : U} {base : U → U → Prop} {step : U → U → U → Prop}
    (op : Nat → Nat → Nat)
    (init : ∀ a v, base (W.num a) v ↔ v = W.num (op a 0))
    (next : ∀ a i v, step (W.num a) (W.num (op a i)) v ↔ v = W.num (op a (i+1)))
    : W.IterGraph base step x y z ↔ W.NumGraph op x y z := by
  constructor
  · rintro ⟨_,rfl,hx,hy,hz,_,rfl,G,fg,out,start,run⟩
    obtain ⟨a,rfl⟩ := (W.mem_omega _).mp hx
    obtain ⟨b,rfl⟩ := (W.mem_omega _).mp hy
    have ind (i) (hi : i ≤ b) : W.mem (W.num i) (W.succ (W.num b)) :=
      (W.mem_num _ (b+1)).mpr ⟨i,Nat.lt_succ_of_le hi,rfl⟩
    have val (i) (hi : i ≤ b) : W.cell G (W.num i) (W.num (op a i)) := by
      induction i with
      | zero =>
        obtain ⟨_,_,rfl,v,_,cv,hv⟩ := start
        rw [← (init a v).mp hv]
        exact cv
      | succ i ih =>
        obtain ⟨_,_,rfl,u,hu,v,_,cu,cv,step'⟩ := run _ ((W.mem_num _ b).mpr ⟨i,hi,rfl⟩)
        have h := Nat.le_of_lt hi
        have e := fg.2.2 _ (ind i h) _ hu _ (W.num_omega (op a i)) cu (ih h)
        rw [e] at step'
        rw [← (next a i v).mp step']
        exact cv
    exact ⟨a,b,rfl,rfl,fg.2.2 _ (ind b (Nat.le_refl b)) _ hz _ (W.num_omega _)
      out (val b (Nat.le_refl b))⟩
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    let F := W.num ∘ op a ∘ W.indexOf
    have ma : ∀ i, W.mem i (W.num (b+1)) → W.mem (F i) W.omega :=
      fun i _ => W.num_omega _
    have sx : W.sub (W.num (b+1)) (W.V W.omega) :=
      fun {_} hi => W.ord_subV W.omega_ord (W.omega_ord.1 (W.num_omega _) hi)
    let R := fun i j => W.mem i (W.num (b+1)) ∧ F i = j
    let G := W.rel W.omega W.omega R
    have cell (i j : U) : W.cell G i j ↔ W.mem i (W.num (b+1)) ∧ F i = j := by
      unfold World.cell G
      rw [W.mem_rel]
      refine ⟨fun h => h.2.2,fun h => ⟨sx h.1,?_,h⟩⟩
      rw [← h.2]
      exact W.ord_subV W.omega_ord (ma i h.1)
    have fg : W.SetFun (W.num (b+1)) W.omega G := by
      refine ⟨?_,?_,?_⟩
      · intro p hp
        obtain ⟨i,j,rfl,_,_,hi,e⟩ := (W.rel_iff ..).mp hp
        exact ⟨i,hi,j,e ▸ ma i hi,rfl⟩
      · exact fun i hi => ⟨_,ma i hi,(cell ..).mpr ⟨hi,rfl⟩⟩
      · exact fun i _ j _ t _ h k => ((cell ..).mp h).2.symm.trans ((cell ..).mp k).2
    have lt (i : Nat) (hi : i ≤ b) : W.mem (W.num i) (W.num (b+1)) :=
      (W.mem_num _ _).mpr ⟨i,Nat.lt_succ_of_le hi,rfl⟩
    have val (i : Nat) (hi : i ≤ b) : W.cell G (W.num i) (W.num (op a i)) := by
      refine (cell ..).mpr ⟨lt i hi,?_⟩
      simp only [F,Function.comp_apply,W.index_num]
    refine ⟨W.omega,rfl,W.num_omega a,W.num_omega b,W.num_omega (op a b),
      W.num (b+1),rfl,G,fg,val b (Nat.le_refl _),
      ⟨_,lt 0 (Nat.zero_le _),rfl,_,W.num_omega _,val 0 (Nat.zero_le _),(init a _).mpr rfl⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (W.mem_num _ _).mp hi
    exact ⟨_,lt (j+1) hj,rfl,_,W.num_omega _,_,W.num_omega _,
      val j (Nat.le_of_lt hj),val (j+1) hj,(next a j _).mpr rfl⟩

namespace Uniform.Env
variable {I : Type 1} {c : Env I} {x : ∀ i, c.U i}

def natD (vx : c.Var x) : c.D (fun i => (c.w i).mem (x i) (c.w i).omega) := by
  have d : c.D (fun i => ∃ w, w = (c.w i).omega ∧ (c.w i).mem (x i) w) := by
    repeat' first | apply omegaD | unifStep
  exact d.congr fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h, fun h => ⟨_,rfl,h⟩⟩

def numD (n : Nat) (vx : c.Var x) : c.D (fun i => x i = (c.w i).num n) := by
  induction n generalizing I with
  | zero => exact empty vx
  | succ n ih =>
    have d : c.D (fun i => ∃ w, w = (c.w i).num n ∧ x i = (c.w i).succ w) :=
      ex (r := fun i w => w = (c.w i).num n ∧ x i = (c.w i).succ w)
        ((ih (new c)).conj (succ (new c) vx.old))
    exact d.congr fun _ => ⟨fun ⟨_,e,h⟩ => by rw [e] at h; exact h,
      fun h => ⟨_,rfl,h⟩⟩

set_option maxHeartbeats 1500000

variable {y z : ∀ i, c.U i}

def addD (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => ∃ a b : Nat, x i = (c.w i).num a ∧ y i = (c.w i).num b ∧
      z i = (c.w i).num (a+b)) := by
  have d : c.D (fun i => (c.w i).IterGraph (fun t v => v = t)
      (fun _ u v => v = (c.w i).succ u) (x i) (y i) (z i)) := by
    unfold IterGraph
    repeat' first | apply setFunD | apply cellD | apply omegaD | apply succ | apply empty | unifStep
  exact d.congr fun i => (c.w i).iter_iff Nat.add (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

def mulD (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => ∃ a b : Nat, x i = (c.w i).num a ∧ y i = (c.w i).num b ∧
      z i = (c.w i).num (a*b)) := by
  have d : c.D (fun i => (c.w i).IterGraph (fun _ v => v = (c.w i).empty)
      (fun t u v => (c.w i).NumGraph Nat.add u t v) (x i) (y i) (z i)) := by
    unfold IterGraph
    repeat' first | apply setFunD | apply addD | apply cellD | apply omegaD | apply succ |
      apply empty | unifStep
  exact d.congr fun i => (c.w i).iter_iff Nat.mul (fun _ _ => Iff.rfl)
    (fun a n v => (c.w i).numGraph_iff Nat.add (a*n) a v)

def powD (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => ∃ a b : Nat, x i = (c.w i).num a ∧ y i = (c.w i).num b ∧
      z i = (c.w i).num (a^b)) := by
  have d : c.D (fun i => (c.w i).IterGraph (fun _ v => v = (c.w i).num 1)
      (fun t u v => (c.w i).NumGraph Nat.mul u t v) (x i) (y i) (z i)) := by
    unfold IterGraph
    repeat' first | apply setFunD | apply mulD | apply cellD | apply omegaD | apply numD 1 |
      apply empty | apply succ | unifStep
  exact d.congr fun i => (c.w i).iter_iff Nat.pow (fun _ _ => Iff.rfl)
    (fun a n v => (c.w i).numGraph_iff Nat.mul (a^n) a v)

end Uniform.Env
end LTF.C.World

import LTF.TOP2.BranchPosition

/-!
# A fixed PA test for all signed clauses of a set formula

The counter in the negative universal clause uses the very same
address term as the bit being denied. The universal in the positive
clause introduces one more PA name, with all old arguments lifted.
-/
namespace LTF.TOP2.Branch.Compile
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.H6.Names.Code (digit sat_digit)
variable {M : Type} [Ops M] {n : Nat}

def Node (p : Fm) (k : M) (u : M → Prop) (θ : Nat → M) : Prop :=
  match p with
  | .eq .. | .mem .. => True
  | .neg q =>
    let a := address (.neg q) θ
    let b := address q θ
    lt a k → lt b k → (u a ↔ ¬ u b)
  | .imp q r =>
    let a := address (.imp q r) θ
    let b := address q θ
    let c := address r θ
    lt a k → lt b k → lt c k → (u a ↔ (u b → u c))
  | .all i q =>
    let a := address (.all i q) θ
    let b := fun x => address q (setAt θ i x)
    lt a k →
      (∀ x, lt (b x) k → u a → u (b x)) ∧
      (lt (b (counter a)) k → ¬ u a → ¬ u (b (counter a)))

theorem respect (p : Fm) (k : M) (u : M → Prop) (θ η : Nat → M)
    (h : ∀ j, j < span p → θ j = η j) :
    Node p k u θ ↔ Node p k u η := by
  have e := congrAddress p h
  cases p with
  | eq i j | mem i j => rfl
  | neg q => simp only [Node,e,congrAddress q h]
  | imp q r =>
    have b := congrAddress q (θ := θ) (η := η)
      (fun j hj => h j (by simp only [span]; omega))
    have c := congrAddress r (θ := θ) (η := η)
      (fun j hj => h j (by simp only [span]; omega))
    simp only [Node,e,b,c]
  | all i q =>
    have b (x : M) : address q (setAt θ i x) = address q (setAt η i x) :=
      congrFun (congrInstance q i h) x
    simp only [Node,e,b]

def nodeF (p : Fm) (k u : Term n) (θ : Nat → Term n) : Form n :=
  match p with
  | .eq .. | .mem .. => .eq k k
  | .neg q =>
    let a := pos (.neg q) θ
    let b := pos q θ
    .imp (.lt a k) (.imp (.lt b k) (.iff (digit u a) (.neg (digit u b))))
  | .imp q r =>
    let a := pos (.imp q r) θ
    let b := pos q θ
    let c := pos r θ
    .imp (.lt a k) (.imp (.lt b k) (.imp (.lt c k)
      (.iff (digit u a) (.imp (digit u b) (digit u c)))))
  | .all i q =>
    let a := pos (.all i q) θ
    let b := pos q (setAt (fun j => (θ j).lift) i (.var 0))
    let c := pos q (setAt θ i (challenge a))
    .imp (.lt a k)
      (.and (.all (.imp (.lt b k.lift) (.imp (digit u.lift a.lift) (digit u.lift b))))
        (.imp (.lt c k) (.imp (.neg (digit u a)) (.neg (digit u c)))))

theorem atNode (σ : Fin n → M) (p : Fm) (k u : Term n) (θ : Nat → Term n) :
    sat σ (nodeF p k u θ) ↔
      Node p (val σ k) (bit (val σ u)) (fun i => val σ (θ i)) := by
  cases p with
  | eq i j | mem i j => simp only [nodeF,sat,Node,eq_self]
  | neg q | imp q r => simp only [nodeF,sat,sat_iff,sat_digit,atPos,Node]
  | all i q =>
    simp only [nodeF,sat,sat_and,sat_digit,val_lift,atBound]
    simp only [atInstance,atChallenge]
    simp only [atPos,Node]

def every (p : Fm) : Form 10 :=
  let d := span p
  bind d (nodeF p (.var (param d (0 : Fin 10))) (.var (param d (1 : Fin 10))) (arg d))

theorem atEvery (σ : Fin 10 → M) (p : Fm) :
    sat σ (every p) ↔ ∀ θ, Node p (σ 0) (bit (σ 1)) θ := by
  simp only [every,atBind,atNode,val,join_param]
  constructor
  · exact fun h θ => atArgs σ θ (respect p (σ 0) (bit (σ 1))) h
  · exact fun h v => h (readArgs σ v)

def signedF : Fm → Form 10
  | .eq .. | .mem .. => .eq (.var 0) (.var 0)
  | .neg q => .and (signedF q) (every (.neg q))
  | .imp q r => .and (signedF q) (.and (signedF r) (every (.imp q r)))
  | .all i q => .and (signedF q) (every (.all i q))

theorem atSigned (σ : Fin 10 → M) (p : Fm) :
    sat σ (signedF p) ↔ Signed (σ 0) (bit (σ 1)) p := by
  induction p with
  | eq i j | mem i j => simp only [signedF,sat,Signed,eq_self]
  | neg q ih | all i q ih => simp only [signedF,sat_and,ih,atEvery,Node,Signed]
  | imp q r ih jh => simp only [signedF,sat_and,ih,jh,atEvery,Node,Signed]

#print axioms atNode
#print axioms atEvery
#print axioms atSigned
end LTF.TOP2.Branch.Compile

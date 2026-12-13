import LTF.G.UnitCells
import LTF.G.UnitPA

/-! Separate the arithmetic tests from the surrounding environment. The
arguments can be arbitrary model elements. In particular no certificate
correctness or standard bound on a path or a column is used here. -/
namespace LTF.LA34.Coordinates
open Laver.Arith
open LTF.A.Model
open LTF.D.Internal (readF actionF two valueF dividesF below fixesF fixBody hitF
  guardF prefixF fixedRow payload witnessesF)
open LTF.D.Internal.Supply (adjacent column radix)
open LTF.G.UnitPA.Coded (orbit edgeF tests walk movedPrefix samePrefix visitTest)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {M : Type} [Ops M] {n : Nat}

def Digit (s u i x : M) : Prop :=
  lt x s ∧ ∃ q, lt q (add u (num 1)) ∧ ∃ r, lt r (pow s i) ∧
    u = add r (mul (pow s i) (add x (mul s q)))

theorem digitAt (σ : Fin n → M) (s u i x : Term n) :
    sat σ (readF s u i x) ↔ Digit (val σ s) (val σ u) (val σ i) (val σ x) := by
  simp only [readF,digitF,BForm.toForm,sat_ex,sat_and,sat,val_lift,val,Digit]
  <;> rfl

def Act (s m q x y : M) : Prop :=
  lt x s ∧ ∃ z, Digit (add (pow (num 2) s) (num 1)) m
    (add (pow (num 2) x) (mul (pow (num 2) s) q)) z ∧
    lt y s ∧ (∃ k, z = mul (pow (num 2) y) k) ∧
      ¬ ∃ k, z = mul (pow (num 2) (add y (num 1))) k

theorem actAt (σ : Fin n → M) (s m q x y : Term n) :
    sat σ (actionF s m q x y) ↔ Act (val σ s) (val σ m) (val σ q) (val σ x) (val σ y) := by
  have cell (ρ : Fin (n+1) → M) (d c a b t : Term (n+1)) :
      sat ρ (cellF d c a b t).toForm ↔ Digit (add (val ρ d) (num 1)) (val ρ c)
        (add (val ρ b) (mul (val ρ d) (val ρ a))) (val ρ t) :=
    digitAt ρ (.add d (.num 1)) c (.add b (.mul d a)) t
  simp only [actionF,cell,valueF,dividesF,two,Laver.Arith.next,sat_ex,sat_and,
    sat,val_lift,val,Act]
  <;> rfl

def Path (s m p j x y : M) : Prop :=
  ∃ u, Digit s u (num 0) x ∧ Digit s u j y ∧
    (∀ i, lt i j → ∃ v w, Digit s u i v ∧ Digit s u (add i (num 1)) w ∧ Act s m p v w) ∧
    (num 0 : M) = num 0

theorem orbitAt (σ : Fin n → M) (s m p j x y : Term n) :
    sat σ (orbit s m p j x y) ↔
      Path (val σ s) (val σ m) (val σ p) (val σ j) (val σ x) (val σ y) := by
  simp only [orbit,tests,List.foldr,below,adjacent,Laver.Arith.next,
    sat_ex,sat_and,sat,digitAt,actAt,val_lift,val,Path]
  <;> rfl

def Fix (s m q a : M) := ∀ i, lt i a → Act s m q i i
def Hit (s m q u t i : M) :=
  ∃ x y, Digit s u i x ∧ Digit s t i y ∧ Act s m q x y
def Guard (s m q t r : M) :=
  ∃ x y z, Digit s t r x ∧ Digit s t (add r (num 1)) y ∧ Act s m q x z ∧ ¬ lt y z

private theorem fixesAt (σ : Fin n → M) (s m q a : Term n) :
    sat σ (fixesF s m q a) ↔ Fix (val σ s) (val σ m) (val σ q) (val σ a) := by
  simp only [fixesF,fixBody,below,sat,actAt,val_lift,Fix]
  <;> rfl

private theorem hitAt (σ : Fin n → M) (s m q u t i : Term n) :
    sat σ (hitF s m q u t i) ↔
      Hit (val σ s) (val σ m) (val σ q) (val σ u) (val σ t) (val σ i) := by
  simp only [hitF,sat_ex,sat_and,digitAt,actAt,val_lift,Hit]
  <;> rfl

private theorem guardAt (σ : Fin n → M) (s m q t r : Term n) :
    sat σ (guardF s m q t r) ↔
      Guard (val σ s) (val σ m) (val σ q) (val σ t) (val σ r) := by
  simp only [guardF,sat_ex,sat_and,sat,digitAt,actAt,Laver.Arith.next,val_lift,val,Guard]
  <;> rfl

def Witnesses (h s m a u t : M) :=
  ∀ i, lt i h → ∃ q, (lt q (pow (num 2) s) ∧ Fix s m q a) ∧
    (∀ j, lt j (add i (num 1)) → Hit s m q u t j) ∧ Guard s m q t i

private theorem witnessesAt (σ : Fin n → M) (h s m a u t : Term n) :
    sat σ (witnessesF h s m a u t) ↔
      Witnesses (val σ h) (val σ s) (val σ m) (val σ a) (val σ u) (val σ t) := by
  have shift (i q : M) (p : Form (n+1)) :
      sat (ext q (ext i σ)) (p.sub (Sub.shift n).up) ↔ sat (ext q σ) p :=
    I.sat_skip σ i q p
  simp only [witnessesF,below,sat,sat_ex,sat_and,shift,payload,prefixF,
    fixedRow,two,Laver.Arith.next,hitAt,guardAt,fixesAt,val_lift,val,Witnesses]
  <;> rfl

def Column (h s u : M) := ∀ i, lt i h →
  ∃ x y, Digit s u i x ∧ Digit s u (add i (num 1)) y ∧ lt x y

def Edge (s h m u v : M) :=
  Column h s u ∧ Column h s v ∧
    (∃ a b, Digit s u (num 0) a ∧ Digit s u h b ∧
      (∃ c, Digit s v (num 0) c ∧ lt b c) ∧ Witnesses h s m a u v) ∧
    (num 0 : M) = num 0

private theorem edgeAt (σ : Fin n → M) (s h m u v : Term n) :
    sat σ (edgeF s h m u v) ↔ Edge (val σ s) (val σ h) (val σ m) (val σ u) (val σ v) := by
  simp only [edgeF,tests,List.foldr,column,below,adjacent,D.Internal.Supply.edge,
    sat_ex,sat_and,sat,digitAt,witnessesAt,Laver.Arith.next,val_lift,val,Edge,Column]
  <;> rfl

def Walk (s h m path c t : M) :=
  let d := pow s (add h (num 1))
  (∃ u, Digit d path (num 0) u ∧ Edge s h m c u) ∧
    (∀ i, lt i (num 144) → ∃ u v, Digit d path i u ∧
      Digit d path (add i (num 1)) v ∧ Edge s h m u v) ∧
    (∃ u x y, Digit d path (num 144) u ∧ Digit s u h x ∧
      Digit s t (num 2) y ∧ lt x y ∧ (num 0 : M) = num 0) ∧
    (num 0 : M) = num 0

private theorem walkAt (σ : Fin n → M) (s h m path c t : Term n) :
    sat σ (walk s h m path c t) ↔
      Walk (val σ s) (val σ h) (val σ m) (val σ path) (val σ c) (val σ t) := by
  simp only [walk,tests,List.foldr,radix,below,adjacent,sat_ex,sat_and,sat,digitAt,
    edgeAt,Laver.Arith.next,val_lift,val,Walk]
  <;> rfl

def Visit (s h m b o po cut t w a c path : M) :=
  lt w (pow (num 2) s) ∧
    (∃ z, Digit s b h z ∧ Fix s m w (add z (num 1))) ∧ Fix s m w cut ∧
    Edge s h m b a ∧ Edge s h m a c ∧ Walk s h m path c t ∧
    (∀ i, lt i (num 6) → Hit s m w o a i) ∧
    (∀ i, lt i (num 6) → Hit s m w po c i) ∧
    (∀ i, lt i (num 2) → ∃ z, Digit s a i z ∧ Digit s t i z) ∧
    (num 0 : M) = num 0

theorem visitTestAt (σ : Fin n → M) (s h m b o po cut t w a c path : Term n) :
    sat σ (visitTest s h m b o po cut t w a c path) ↔
      Visit (val σ s) (val σ h) (val σ m) (val σ b) (val σ o) (val σ po)
        (val σ cut) (val σ t) (val σ w) (val σ a) (val σ c) (val σ path) := by
  simp only [visitTest,tests,List.foldr,two,movedPrefix,samePrefix,below,
    sat_ex,sat_and,sat,digitAt,edgeAt,hitAt,walkAt,fixesAt,Laver.Arith.next,
    val_lift,val,Visit]
  <;> rfl

end LTF.LA34.Coordinates

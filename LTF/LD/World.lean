import LTF.LD.Zero
import LTF.D.Mark

/-! The common predecessor property is stable under the two actual
restrictions. Hence all three quotient interpretations agree on atoms
and domain, even when the intervening marker does not exist. -/
namespace LTF.LD
open Laver.Arith (Form)
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs (Frame World quotient interior)
open LTF.LD.Root (bottom common empty)
open LTF.G.UnitPA.Coded (number_below sat_read)
open LaverReflection (T slot)

set_option maxRecDepth 4096

structure WorldSpec (w : World) : Prop where
  dom : ∀ {M : Type} [Ops M] [IsPA M] {n : Nat} (ρ : Fin n → M) (x : T),
    sat ρ (w.dom x n)
  same : ∀ {M : Type} [Ops M] [IsPA M] {n : Nat} (ρ : Fin n → M) (x y : T),
    ¬ sat ρ (w.same x y n)
  mem : ∀ {M : Type} [Ops M] [IsPA M] {n : Nat} (ρ : Fin n → M) (x y : T),
    ¬ sat ρ (w.mem x y n)

namespace Incidence
variable {M : Type} [Ops M] {n : Nat}

structure Rooted (s : Form 10) : Prop where
  first : ∀ {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) (z x : M),
    sat (ext x (ext z ρ)) s → sat (ext bottom (ext z ρ)) s
  leaf : ∀ {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) (x : M),
    ¬ sat (ext x (ext bottom ρ)) s

private def basis (k : Nat) (σ : Fin (8+k) → M) : Fin 8 → M := fun i => σ (param k i)

omit [Ops M] in
private theorem pop (k : Nat) (σ : Fin (8+k) → M) (x : M) :
    basis (k+1) (ext x σ) = basis k σ := rfl

private theorem two (k : Nat) (σ : Fin (8+k) → M) (s : Form 10) (i j : Fin (8+k)) :
    sat σ (Raw.two k s i j) ↔ sat (ext (σ i) (ext (σ j) (basis k σ))) s := by
  rw [Raw.two,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun ρ => sat ρ s)
  funext u
  refine Fin.cases ?_ (fun v => ?_) u
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) v <;> rfl

private def Double (s : Form 10) (ρ : Fin 8 → M) (x y z : M) :=
  ∀ v, sat (ext v (ext z ρ)) s ↔ (v ≠ x → v = y)

private theorem doubleAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M)
    (i j z : Fin (8+k)) :
    sat σ (Raw.double s k i j z) ↔ Double s (basis k σ) (σ i) (σ j) (σ z) := by
  simp only [Raw.double,sat,sat_iff,two (k+1),pop k]
  <;> rfl

private theorem unaryAt (σ : Fin n → M) (f : Frame) (s : Form 9) (x : T) :
    sat σ (Signs.unary f s x n) ↔ sat (ext (val σ (x n)) (fun i => val σ (f i n))) s := by
  rw [Signs.unary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun ρ => sat ρ s)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem binaryAt (σ : Fin n → M) (f : Frame) (s : Form 10) (x y : T) :
    sat σ (Signs.binary f s x y n) ↔
      sat (ext (val σ (x n)) (ext (val σ (y n)) (fun i => val σ (f i n)))) s := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun ρ => sat ρ s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

variable {s : Form 10} [IsPA M]

private theorem well (h : Rooted s) (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) (Raw.well s) := by
  simp only [Raw.well,sat,sat_ex,sat_and,two 2,two 3,two 4,pop 0,pop 1,pop 2,pop 3]
  rintro ⟨z,hz,step⟩
  obtain ⟨u,_,hu⟩ := step bottom (h.first ρ z x hz)
  exact h.leaf ρ u hu

private theorem impossible (h : Rooted s) (ρ : Fin 8 → M) (x y b c w : M)
    (hb : Double s ρ x x b) (hc : Double s ρ x y c) (hw : Double s ρ b c w) : False := by
  have hwb := (hw b).mpr (fun ne => (ne rfl).elim)
  have hxb := (hb x).mpr (fun _ => rfl)
  have hxc := (hc x).mpr (fun ne => (ne rfl).elim)
  have nb : bottom ≠ b := fun e => h.leaf ρ x (e.symm ▸ hxb)
  have e := (hw bottom).mp (h.first ρ w b hwb) nb
  exact h.leaf ρ x (e.symm ▸ hxc)

private theorem distinct (h : Rooted s) (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (Raw.sim s) := by
  intro eq
  obtain ⟨z,hz⟩ := (sat_ex ..).mp eq
  have read := ((sat_and ..).mp hz).2
  simp only [Raw.reads,sat_ex,sat_and,doubleAt s 6,pop 5,pop 4,pop 3] at read
  obtain ⟨w,_,b,c,hb,hc,hw⟩ := read
  exact impossible h _ _ _ b c w hb hc hw

theorem collapse (h : Rooted s) (f : Frame) : WorldSpec (quotient f s) := by
  constructor
  · intro N _ _ n σ x
    exact (unaryAt σ f (Raw.well s) x).mpr (well h _ _)
  · intro N _ _ n σ x y eq
    exact distinct h _ _ _ ((binaryAt σ f (Raw.sim s) x y).mp eq)
  · intro N _ _ n σ x y mem
    obtain ⟨a,ha⟩ := (sat_ex ..).mp mem
    have eq := ((sat_and ..).mp ((sat_and ..).mp ha).2).2
    exact distinct h _ _ _ ((binaryAt (ext a σ) f (Raw.sim s) (slot n) x).mp eq)

theorem old : Rooted oldEdge := by
  constructor
  · intro N _ _ ρ z x h
    rw [oldEdge,sat_and,I.sat_skip,sat_and,sat_lift] at h ⊢
    refine ⟨?_,h.2.1,common ρ z x h.2.2⟩
    obtain ⟨p,hp,_⟩ := (source.old_spec ρ x).mp h.1
    exact (source.old_spec ρ bottom).mpr ⟨p,hp,
      number_below (ext bottom (ext p ρ)) (.var 0) (.var 1) (num 0) rfl⟩
  · intro N _ _ ρ x h
    exact empty ρ x ((sat_and ..).mp ((sat_and ..).mp h).2).2

open LTF.G.UnitPA.Coded (orbit tests cellBelow)
open LTF.D.Internal (below upTerm)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (actionSub)
open LTF.D.Internal.Supply (adjacent)
open Laver.Arith (Term)

private theorem orbitSub {m : Nat} (a b c i y z : Term n) (f : Laver.Arith.Sub n m) :
    (orbit a b c i y z).sub f =
      orbit (a.sub f) (b.sub f) (c.sub f) (i.sub f) (y.sub f) (z.sub f) := by
  simp only [orbit,tests,List.foldr,adjacent,below,Form.and,Form.ex,Form.sub,
    readSub,actionSub,Laver.Arith.next,Term.sub,upTerm] <;> rfl

private def six {α : Type} (a b c i y z : α) : Fin 6 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases i (Fin.cases y (fun _ => z)))))

private def travels (a b c i y z : M) : Prop :=
  sat (six a b c i y z) (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

omit [IsPA M] in
private theorem atOrbit (ρ : Fin n → M) (a b c i y z : Term n) :
    sat ρ (orbit a b c i y z) ↔
      travels (val ρ a) (val ρ b) (val ρ c) (val ρ i) (val ρ y) (val ρ z) := by
  let f : Laver.Arith.Sub 6 n := six a b c i y z
  have e : (fun j => val ρ (f j)) =
      six (val ρ a) (val ρ b) (val ρ c) (val ρ i) (val ρ y) (val ρ z) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  have h := sat_sub ρ f (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  rw [orbitSub,e] at h
  exact h

private theorem atCell (ρ : Fin n → M) (y p : Term n) :
    sat ρ (cellBelow y p) ↔ ∃ c v, val ρ y = pair c v ∧
      (c ≠ num 0 → ∃ t, Gets c (num 6) t ∧ lt t (val ρ p)) := by
  simp only [cellBelow,sat_ex,sat_and,sat,val_lift,sat_read,val] <;> rfl

private def cutPred (u j x : M) : Prop :=
  ∃ s t p l y z, Gets u (num 0) s ∧ Gets u (num 2) t ∧
    Gets u (num 4) p ∧ Gets u (num 6) l ∧ Gets l (num 0) y ∧
    travels s t p j y z ∧ ∃ c v, x = pair c v ∧
      (c ≠ num 0 → ∃ k, Gets c (num 6) k ∧ lt k z)

private theorem leftAt (σ : Fin 10 → M) :
    sat σ (Signs.below (slot 4) (slot 6) (slot 9) 10) ↔
      cutPred (σ 5) (σ 3) (σ 0) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,
    sat_ex,sat_and,Signs.get,sat_read,atOrbit,atCell] <;> rfl

private theorem rightAt (σ : Fin 10 → M) :
    sat σ (Signs.below (slot 4) (slot 6) (slot 8) 10) ↔
      cutPred (σ 5) (σ 3) (σ 1) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,
    sat_ex,sat_and,Signs.get,sat_read,atOrbit,atCell] <;> rfl

omit [IsPA M] in
private theorem keepPath {u j x : M} (h : cutPred u j x) : cutPred u j bottom := by
  obtain ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,ho,_⟩ := h
  exact ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,ho,num 0,num 0,rfl,fun ne => (ne rfl).elim⟩

omit [IsPA M] in
private theorem ambientAt (ρ : Fin 8 → M) (z x : M) :
    sat (ext x (ext z ρ)) (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) ↔
      sat (ext x (ext z ρ)) edge := by
  rw [binaryAt]
  have env : (fun i => val (ext x (ext z ρ)) (Signs.ambient i 10)) = ρ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => Fin.elim0 i) i
    rfl
  rw [env]
  <;> rfl

omit [IsPA M] in
private theorem splitInterior (ρ : Fin 8 → M) (z x : M) :
    sat (ext x (ext z ρ)) interior ↔
      sat (ext x (ext z ρ)) (Signs.below (slot 4) (slot 6) (slot 9) 10) ∧
      sat (ext x (ext z ρ)) (Signs.below (slot 4) (slot 6) (slot 8) 10) ∧
      sat (ext x (ext z ρ)) edge := by
  simp only [interior,LaverReflection.both,sat_and]
  exact and_congr Iff.rfl (and_congr Iff.rfl (ambientAt ρ z x))

private theorem cutsAt (ρ : Fin 8 → M) (z x : M) :
    sat (ext x (ext z ρ)) interior ↔
      cutPred (ρ 3) (ρ 1) x ∧ cutPred (ρ 3) (ρ 1) z ∧ sat (ext x (ext z ρ)) edge :=
  (splitInterior ρ z x).trans
    (and_congr (leftAt (ext x (ext z ρ))) (and_congr (rightAt (ext x (ext z ρ))) Iff.rfl))

theorem middle : Rooted interior := by
  constructor
  · intro N _ _ ρ z x h
    obtain ⟨hx,hz,edgeX⟩ := (cutsAt ρ z x).mp h
    exact (cutsAt ρ z bottom).mpr ⟨keepPath hx,hz,common ρ z x edgeX⟩
  · intro N _ _ ρ x h
    exact empty ρ x ((cutsAt ρ bottom x).mp h).2.2

end Incidence

theorem baseSpec (f : Frame) : WorldSpec (quotient f edge) :=
  Incidence.collapse (s := edge) ⟨common,Root.empty⟩ f

theorem oldSpec (f : Frame) : WorldSpec (quotient f oldEdge) :=
  Incidence.collapse Incidence.old f

theorem interiorSpec (f : Frame) : WorldSpec (quotient f interior) :=
  Incidence.collapse Incidence.middle f

end LTF.LD

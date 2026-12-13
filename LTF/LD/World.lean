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

private def dropLabel : Laver.Arith.Sub 16 16 :=
  fun i => if i.val = 6 then .num 0 else .var i

private def path : Form 16 :=
  orbit (.var 5) (.var 4) (.var 3) (.var 9) (.var 1) (.var 0)

private theorem pathSub : path.sub dropLabel = path := by
  rw [path,orbitSub] <;> rfl

omit [IsPA M] in
private theorem pathChange (σ : Fin 9 → M) (x u a b c l y z : M) :
    sat (ext z (ext y (ext l (ext c (ext b (ext a (ext x σ))))))) path ↔
    sat (ext z (ext y (ext l (ext c (ext b (ext a (ext u σ))))))) path := by
  rw [← pathSub,sat_sub,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun f => sat f path)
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
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  simp only [dropLabel,show k.succ.succ.succ.succ.succ.succ.succ.val ≠ 6 by omega,
    if_false,val,ext_succ]

private theorem firstCut (σ : Fin 9 → M) (x : M)
    (h : sat (ext x σ) (Signs.below (slot 4) (slot 6) (slot 9) 10)) :
    sat (ext bottom σ) (Signs.below (slot 4) (slot 6) (slot 9) 10) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,
    sat_ex,sat_and,Signs.get,sat_read] at h ⊢
  obtain ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,ho,_⟩ := h
  refine ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,(pathChange σ x bottom s t p l y z).mp ho,?_⟩
  exact number_below _ _ _ (num 0) rfl

private theorem otherCut (σ : Fin 9 → M) (x : M)
    (h : sat (ext x σ) (Signs.below (slot 4) (slot 6) (slot 8) 10)) :
    sat (ext bottom σ) (Signs.below (slot 4) (slot 6) (slot 8) 10) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,
    sat_ex,sat_and,Signs.get,sat_read] at h ⊢
  obtain ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,ho,hc⟩ := h
  refine ⟨s,t,p,l,y,z,hs,ht,hp,hl,hy,(pathChange σ x bottom s t p l y z).mp ho,?_⟩
  simp only [cellBelow,sat_ex,sat_and,sat,val_lift,sat_read,val] at hc ⊢
  exact hc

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

theorem middle : Rooted interior := by
  constructor
  · intro N _ _ ρ z x h
    rw [splitInterior] at h ⊢
    exact ⟨firstCut _ x h.1,otherCut _ x h.2.1,common ρ z x h.2.2⟩
  · intro N _ _ ρ x h
    exact empty ρ x ((splitInterior ..).mp h).2.2

end Incidence

theorem baseSpec (f : Frame) : WorldSpec (quotient f edge) :=
  Incidence.collapse (s := edge) ⟨common,Root.empty⟩ f

theorem oldSpec (f : Frame) : WorldSpec (quotient f oldEdge) :=
  Incidence.collapse Incidence.old f

theorem interiorSpec (f : Frame) : WorldSpec (quotient f interior) :=
  Incidence.collapse Incidence.middle f

end LTF.LD

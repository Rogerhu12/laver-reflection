import LTF.B.Recode.Rows
import LTF.B.Recode.Branches
import LTF.A.ArithmeticNum
import LTF.Integration.Compare

/-!
Use the five-slot formula literally. Quantification in Ready is over
placements of a row in a larger tape. It lets the producer of a row use
only the earlier tags it actually needs, without rechecking the whole
tape after every change of base.
-/
namespace LTF.B.Recode
open Laver.Arith (Form)
open LTF.A.Model
open LTF.I.Direct (independent)
variable {M : Type} [Ops M]

def line (q : M) := A.Model.node 5 q (num 0)
def well (q h : M) := A.Model.node 0 q (pair h (num 0))

/-- Levels 5,6,7 hold base, length, code. Level 8 holds the current index. -/
def prior : LaverReflection.Prior := fun k xs =>
  LaverReflection.someLt (LaverReflection.slot 8) fun j =>
    LaverReflection.digit (LaverReflection.slot 5) (LaverReflection.slot 7) j
      (LaverReflection.tag k xs)

def rowEnv (ρ : Fin 5 → M) (B l c i r : M) : Fin 10 → M :=
  ext r (ext i (ext c (ext l (ext B ρ))))

def checkRow (ρ : Fin 5 → M) (B l c i r : M) :=
  sat (rowEnv ρ B l c i r) (LaverReflection.proofRule prior (LaverReflection.slot 9) 10)

/-- Alongside the actual rule, retain both premises of an implication
formation for later MP and for replay of a converted scheme. -/
def Ready (P : M → Prop) (r : M) :=
  (∀ (ρ : Fin 5 → M) B l c i, (∀ x, P x → Seen B c i x) → checkRow ρ B l c i r) ∧
  (∀ a b h, r = well (arrow a b) h → P (well a h) ∧ P (well b h))

theorem readyMono : MonotoneRows (Ready (M := M)) := by
  intro P Q r f h
  exact ⟨fun ρ B l c i g => h.1 ρ B l c i (fun x hx => g x (f x hx)),
    fun a b k e => ⟨f _ (h.2 a b k e).1,f _ (h.2 a b k e).2⟩⟩

/-- A construction invariant for producing a tape with conclusion q.
The wf witness must be in that same tape. Its height can be chosen
above any requested internal name before generating the tape. -/
def Built (q : M) := ∀ m : M, ∃ B l c, lt (num 1) B ∧ lt c (pow B l) ∧
  (∃ i, lt i l ∧ S i = l ∧ Dig B c i (line q)) ∧
  ValidRows Ready B c l ∧ ∃ h, lt m h ∧ Seen B c l (well q h)

theorem supply {n : Nat} {ρ : Fin n → M} {p : Form (n+1)}
    (x : M) (h : sat (ext x ρ) p) : sat ρ (.ex p) :=
  (sat_ex ρ p).mpr ⟨x,h⟩

theorem combine {n : Nat} {ρ : Fin n → M} {p q : Form n}
    (h : sat ρ p) (g : sat ρ q) : sat ρ (.and p q) :=
  (sat_and ρ p q).mpr ⟨h,g⟩

variable [IsPA M]

scoped macro "writeCertifiedDigit " d:term : tactic =>
  `(tactic|
    (obtain ⟨hv,q,hq,r,hr,e⟩ := Dig.spec.mp $d
     refine combine hv ?_
     refine supply q ?_
     refine combine hq ?_
     refine supply r ?_
     exact combine hr e))

/-- Forget the construction invariant and supply the actual proof number. -/
theorem Built.out {q : M} (p : Built q) (u a b : M) :
    ∃ e, sat (ext q (ext u (ext e (ext a (ext b Fin.elim0))))) independent.proof := by
  obtain ⟨B,l,c,hB,hc,⟨i,hi,hl,last⟩,rows,_⟩ := p (num 0)
  let e := pair B (pair l c)
  let ρ := ext q (ext u (ext e (ext a (ext b Fin.elim0))))
  refine ⟨e,?_⟩
  change sat ρ (LaverReflection.prfTE (LaverReflection.slot 2) (LaverReflection.slot 4) 5)
  refine supply B ?_
  refine supply l ?_
  refine supply c ?_
  refine combine rfl ?_
  refine combine hB ?_
  refine combine hc ?_
  refine combine ?_ ?_
  · refine supply i ?_
    refine combine hi ?_
    refine combine hl ?_
    writeCertifiedDigit last
  · intro j hj
    obtain ⟨r,d,g⟩ := rows j hj
    refine supply r ?_
    refine combine d.1 ?_
    refine combine ?_ ?_
    · writeCertifiedDigit d
    · exact g.1 ρ B l c j (fun _ h => h)

/-- The rule-5 MP alternative refers to three earlier rows, including the
formation of its conclusion. All three are read with the new base. -/
theorem readyMP {P : M → Prop} {a b h : M}
    (ha : P (line a)) (hab : P (line (arrow a b))) (hw : P (well b h)) :
    Ready P (line b) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨j,hj,dj⟩ := move _ ha
    obtain ⟨k,hk,dk⟩ := move _ hab
    obtain ⟨w,hw',dw⟩ := move _ hw
    unfold checkRow
    intro _ _ _ _ _
    refine supply b ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply h ?_
      refine supply w ?_
      refine combine hw' ?_
      writeCertifiedDigit dw
    · intro _ _ _ hn
      apply False.elim
      apply hn
      refine supply a ?_
      refine combine ?_ ?_
      · refine supply j ?_
        refine combine hj ?_
        writeCertifiedDigit dj
      · refine supply k ?_
        refine combine hk ?_
        writeCertifiedDigit dk
  · intro x y z e
    have ht : (5 : Nat) = 0 := (A.Model.node_inj (i := 5) (j := 0) e).1
    cases ht

theorem builtMP : Modus (Built (M := M)) := by
  intro a b left right m
  obtain ⟨B,n,c,_,_,⟨i,hi,_,di⟩,rows,h,hm,w,hw,dw⟩ := left m
  obtain ⟨C,l,d,_,_,⟨j,hj,_,dj⟩,rows',_⟩ := right m
  obtain ⟨r,dr,ready⟩ := rows w hw
  have eq := dr.unique dw
  obtain ⟨k,hk,dk⟩ := (ready.2 a b h eq).2
  have wf : Seen B c n (well b h) := ⟨k,lt_trans hk hw,dk⟩
  have last : Ready (fun x => Seen B c n x ∨ Seen C d l x) (line b) :=
    readyMP (a := a) (h := h) (.inr ⟨j,hj,dj⟩) (.inl ⟨i,hi,di⟩) (.inl wf)
  obtain ⟨K,t,big,bound,out,valid,keep⟩ := joinRows (R := Ready) readyMono rows rows' last
  exact ⟨K,S (add n l),t,big,bound,⟨add n l,lt_succ_self _,rfl,out⟩,valid,h,hm,keep _ (.inl wf)⟩

def universal (x a : M) := A.Model.node 4 x (pair a (num 0))

theorem readyQuant {P : M → Prop} {x a h : M} (hx : lt x h) (ha : P (well a h)) :
    Ready P (well (universal x a) h) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro skip
    apply False.elim
    apply skip
    refine supply (universal x a) ?_
    refine supply h ?_
    refine combine rfl ?_
    intro _ _ _
    refine supply x ?_
    refine supply a ?_
    refine combine rfl ?_
    refine combine hx ?_
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v k e
    have eq := (A.Model.node_inj (i := 0) (j := 0) e).2.1
    have tag : (4 : Nat) = 3 := (A.Model.node_inj (i := 4) (j := 3) eq).1
    cases tag

theorem readyGen {P : M → Prop} {x a h : M} (ha : P (line a))
    (hw : P (well (universal x a) h)) : Ready P (line (universal x a)) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨j,hj,dj⟩ := move _ ha
    obtain ⟨w,hw',dw⟩ := move _ hw
    unfold checkRow
    intro _ _ _ _ _
    refine supply (universal x a) ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply h ?_
      refine supply w ?_
      refine combine hw' ?_
      writeCertifiedDigit dw
    · intro _ _ _ _
      refine supply x ?_
      refine supply a ?_
      refine combine ?_ rfl
      refine supply j ?_
      refine combine hj ?_
      writeCertifiedDigit dj
  · intro u v k e
    have tag : (5 : Nat) = 0 := (A.Model.node_inj (i := 5) (j := 0) e).1
    cases tag

theorem appendRow {B c n z : M} (rows : ValidRows Ready B c n)
    (step : Ready (Seen B c n) z) :
    ∃ K t, lt (num 1) K ∧ lt t (pow K (S n)) ∧ Dig K t n z ∧
      ValidRows Ready K t (S n) ∧ ∀ y, Seen B c n y → Seen K t (S n) y := by
  have empty : ValidRows Ready B (num 0) (num 0) :=
    fun j hj => False.elim (not_lt_zero j hj)
  obtain ⟨K,t,big,bound,out,valid,keep⟩ :=
    joinRows (R := Ready) readyMono rows empty (readyMono (fun _ hy => Or.inl hy) step)
  rw [add_zero] at bound out valid keep
  exact ⟨K,t,big,bound,out,valid,fun y hy => keep y (.inl hy)⟩

/-- First append the new formation, then use the old theorem and this
formation in the generalization rule. The name x need not be standard. -/
theorem builtGen (x : M) {a : M} (ha : Built a) : Built (universal x a) := by
  intro m
  obtain ⟨B,n,c,_,_,⟨i,hi,_,di⟩,rows,h,hm,wf⟩ := ha (add m x)
  have hx := lt_of_le_of_lt (le_add_left m x) hm
  obtain ⟨K,t,_,_,dw,valid,keep⟩ := appendRow rows (readyQuant hx wf)
  have fg : Seen K t (S n) (well (universal x a) h) := ⟨n,lt_succ_self _,dw⟩
  have th : Seen K t (S n) (line a) := keep _ ⟨i,hi,di⟩
  obtain ⟨L,s,big,bound,out,ok,move⟩ := appendRow valid (readyGen th fg)
  exact ⟨L,S (S n),s,big,bound,⟨S n,lt_succ_self _,rfl,out⟩,ok,h,
    lt_of_le_of_lt (le_add_right m x) hm,move _ fg⟩

end LTF.B.Recode

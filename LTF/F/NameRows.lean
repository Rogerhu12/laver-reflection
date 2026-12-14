import LTF.F.FixedVisits
import LTF.D.EdgeRead

/-! Test the rows used by H5.extra at the actual value of the
numeric label beta(0). The proof uses the non-record branch as well
as the restriction branch of the fixed raw membership formula. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model
open LTF.F.Joint.Decode (hidden)
open LTF.Endpoint (q source outside found cut edge route)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (sat_read cellBelow number_below visit truthTag reading)
open LTF.E.Coded (record readAt usingZ lookup fields onTriple rawRecord)

variable {M : Type} [Ops M] [IsPA M]

def nilName : M := pair (num 0) (num 0)

def Record (r Z : M) : Prop :=
  ∃ a b c d p x l h : M,
    r = pair a (pair b (pair c (pair d (pair p (pair x (pair l (pair h (num 0)))))))) ∧
    Z = pair a (pair b (pair c (pair d (pair x (pair (num 3) (pair (num 4)
      (pair p (pair l (pair (num 1) (pair (num 2) (num 0)))))))))))

omit [IsPA M] in
theorem recordAt (ρ : Fin 8 → M) (Z : M) :
    sat (ext Z ρ) q.record ↔ Record (ρ 3) Z := by
  change sat (ext Z ρ) record ↔ _
  simp only [record,onTriple,rawRecord,sat_sub,D.Internal.Supply.hide,sat_ex,
    E.Coded.Data.equations,sat_and,Record]
  <;> rfl

omit [IsPA M] in
theorem readRecord (ρ : Fin 8 → M) (Z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext Z ρ))))) readAt) :
    sat (ext Z ρ) q.record := by
  simp only [readAt,usingZ,lookup,D.Internal.Supply.hide,sat_ex,sat_and] at h
  obtain ⟨a,b,c,d,p,v,l,w,hr,hz,_⟩ := h
  exact (recordAt ρ Z).mpr ⟨a,b,c,d,p,v,l,w,hr,hz⟩

theorem nilNotRecord (ρ : Fin 8 → M) : ¬ sat (ext nilName ρ) q.record := by
  intro h
  obtain ⟨a,b,c,d,p,x,l,w,_,eq⟩ := (recordAt ρ _).mp h
  have e := (pair_inj eq).2
  exact not_lt_zero _ (lt_of_lt_of_le (pair_pos _ _) (show le _ (num 0) from .inr e.symm))

section
open LTF.D.Internal (readF actionF witnessesF fixesF fixBody hitF below)
open LTF.D.Internal.Coordinates (family familyInst assign)
open LTF.D.Internal.Supply (adjacent column radix)
open LTF.G.UnitPA.Coded (tests visitTest orbit edgeF walk movedPrefix samePrefix parameters)
open Laver.Arith.Term (var)
variable {n : Nat}

private def rawRead : Form 4 := readF (var 0) (var 1) (var 2) (var 3)

omit [IsPA M] in
private theorem dataAt (σ : Fin n → M) (s t u v : Term n) :
    sat σ (readF s t u v) ↔
    sat (ext (val σ s) (ext (val σ t) (ext (val σ u) (fun _ : Fin 1 => val σ v))))
      rawRead := by
  let f : Sub 4 n := Fin.cases s (Fin.cases t (Fin.cases u (fun _ => v)))
  change sat σ ((readF (var 0) (var 1) (var 2) (var 3)).sub f) ↔ _
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun η => sat η rawRead)
  repeat' first | apply Joint.Decode.coordinate | rfl | exact Joint.Decode.emptyEq

private def rawAction : Form 5 := actionF (var 0) (var 1) (var 2) (var 3) (var 4)

omit [IsPA M] in
private theorem moveAt (σ : Fin n → M) (s t u v w : Term n) :
    sat σ (actionF s t u v w) ↔
    sat (ext (val σ s) (ext (val σ t) (ext (val σ u) (ext (val σ v)
      (fun _ : Fin 1 => val σ w))))) rawAction := by
  let f : Sub 5 n := Fin.cases s (Fin.cases t (Fin.cases u (Fin.cases v (fun _ => w))))
  change sat σ (rawAction.sub f) ↔ _
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun η => sat η rawAction)
  repeat' first | apply Joint.Decode.coordinate | rfl | exact Joint.Decode.emptyEq

omit [IsPA M] in
private theorem rowAt (σ : Fin n → M) (a b c d e f : Term n) :
    sat σ (witnessesF a b c d e f) ↔
    sat (ext (val σ f) (ext (val σ e) (ext (val σ d) (ext (val σ c)
      (ext (val σ b) (fun _ : Fin 1 => val σ a)))))) family := by
  rw [← familyInst,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun η => sat η family)
  repeat' first | apply Joint.Decode.coordinate | rfl | exact Joint.Decode.emptyEq


private def edgeFR (s H a u v : M) : Prop :=
  sat (ext s (ext H (ext a (ext u (fun _ : Fin 1 => v)))))
    (edgeF (var 0) (var 1) (var 2) (var 3) (var 4))

omit [IsPA M] in
private theorem edgeFAt (σ : Fin n → M) (s H a u v : Term n) :
    sat σ (edgeF s H a u v) ↔
    edgeFR (val σ s) (val σ H) (val σ a) (val σ u) (val σ v) := by
  simp only [edgeFR,edgeF,tests,List.foldr,column,D.Internal.Supply.edge,adjacent,dataAt,rowAt,
    below,Laver.Arith.next,sat_and,sat_ex,sat,val_lift,val,ext_zero]
  <;> rfl

private def walkR (s H a p c t : M) : Prop :=
  sat (ext s (ext H (ext a (ext p (ext c (fun _ : Fin 1 => t))))))
    (walk (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))

omit [IsPA M] in
private theorem walkAt (σ : Fin n → M) (s H a p c t : Term n) :
    sat σ (walk s H a p c t) ↔
    walkR (val σ s) (val σ H) (val σ a) (val σ p) (val σ c) (val σ t) := by
  simp only [walkR,walk,tests,List.foldr,radix,adjacent,dataAt,edgeFAt,
    below,Laver.Arith.next,sat_and,sat_ex,sat,val_lift,val,ext_zero]
  <;> rfl

private def visitTestR (s H a b o p c t w d e z : M) : Prop :=
  sat (ext s (ext H (ext a (ext b (ext o (ext p (ext c (ext t (ext w (ext d (ext e (fun _ : Fin 1 => z))))))))))))
    (visitTest (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11))

omit [IsPA M] in
private theorem visitTestAt (σ : Fin n → M) (s H a b o p c t w d e z : Term n) :
    sat σ (visitTest s H a b o p c t w d e z) ↔
    visitTestR (val σ s) (val σ H) (val σ a) (val σ b) (val σ o) (val σ p) (val σ c) (val σ t) (val σ w) (val σ d) (val σ e) (val σ z) := by
  simp only [visitTestR,visitTest,tests,List.foldr,D.Internal.two,fixesF,fixBody,edgeFAt,walkAt,
    movedPrefix,samePrefix,hitF,moveAt,dataAt,
    below,Laver.Arith.next,sat_and,sat_ex,sat,val_lift,val,ext_zero]
  <;> rfl


def orbitR (s a b j x y : M) : Prop :=
  sat (ext s (ext a (ext b (ext j (ext x (fun _ : Fin 1 => y))))))
    (orbit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))

omit [IsPA M] in
theorem orbitAt (σ : Fin n → M) (s a b j x y : Term n) :
    sat σ (orbit s a b j x y) ↔
    orbitR (val σ s) (val σ a) (val σ b) (val σ j) (val σ x) (val σ y) := by
  simp only [orbitR,orbit,tests,List.foldr,adjacent,dataAt,moveAt,
    below,Laver.Arith.next,sat_and,sat_ex,sat,val_lift,val,ext_zero]
  <;> rfl

private def visitCore : Form 28 :=
  tests [
    parameters (var 23) (var 14) (var 13) (var 12) (var 11) (var 10) (var 9),
    .eq (var 19) (G.UnitPA.Coded.code (var 5) (var 23) (var 8) (var 7) (var 10)),
    I.Trial.read (var 5) (Term.num 1) (var 4),
    readF (radix (var 14) (var 13)) (var 9) (var 15) (var 6),
    visitTest (var 14) (var 13) (var 12) (var 11) (var 8) (var 7)
      (var 4) (var 6) (var 3) (var 2) (var 1) (var 0)]

private theorem sameCore (σ τ : Fin 28 → M)
    (e0 : σ 0 = τ 0)
    (e1 : σ 1 = τ 1)
    (e2 : σ 2 = τ 2)
    (e3 : σ 3 = τ 3)
    (e4 : σ 4 = τ 4)
    (e5 : σ 5 = τ 5)
    (e6 : σ 6 = τ 6)
    (e7 : σ 7 = τ 7)
    (e8 : σ 8 = τ 8)
    (e9 : σ 9 = τ 9)
    (e10 : σ 10 = τ 10)
    (e11 : σ 11 = τ 11)
    (e12 : σ 12 = τ 12)
    (e13 : σ 13 = τ 13)
    (e14 : σ 14 = τ 14)
    (e15 : σ 15 = τ 15)
    (e19 : σ 19 = τ 19)
    (e23 : σ 23 = τ 23)
    (h : sat σ visitCore) : sat τ visitCore := by
  simp only [visitCore,tests,List.foldr,parameters,visitTestAt,sat_read,dataAt,
    sat_and,sat,radix,G.UnitPA.Coded.code,D.Internal.consT,Laver.Arith.next,val] at h ⊢
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e19,e23] at h
  exact h

private def Stable (M : Type) [Ops M] (i : Nat) (p : Form n) :=
  ∀ σ τ : Fin n → M, (∀ j, j.val ≠ i → σ j = τ j) → sat σ p → sat τ p

omit [IsPA M] in
private theorem hideStable (i k : Nat) (p : Form (n+k))
    (ok : Stable M (i+k) p) : Stable M i (D.Internal.Supply.hide n k p) := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    rw [D.Internal.Supply.hide]
    apply ih
    intro σ τ same h
    rw [sat_ex] at h ⊢
    obtain ⟨x,hx⟩ := h
    refine ⟨x,ok _ _ ?_ hx⟩
    intro j
    refine Fin.cases ?_ (fun l ne => ?_) j
    · exact fun _ => rfl
    · exact same l (fun e => ne (congrArg Nat.succ e))

private theorem coreStable : Stable M 16 visitCore := by
  intro σ τ same
  exact sameCore σ τ
    (same 0 (by decide)) (same 1 (by decide)) (same 2 (by decide))
    (same 3 (by decide)) (same 4 (by decide)) (same 5 (by decide))
    (same 6 (by decide)) (same 7 (by decide)) (same 8 (by decide))
    (same 9 (by decide)) (same 10 (by decide)) (same 11 (by decide))
    (same 12 (by decide)) (same 13 (by decide)) (same 14 (by decide))
    (same 15 (by decide)) (same 19 (by decide)) (same 23 (by decide))

private theorem visitStable : Stable M 1 visit :=
  hideStable (n := 13) 1 15 visitCore coreStable

/-- The constant-test visit has no occurrence of the second input. -/
theorem visitInput (ρ : Fin 9 → M) (k x y t y' : M)
    (h : sat (ext t (ext y (ext x (ext k ρ)))) visit) :
    sat (ext t (ext y' (ext x (ext k ρ)))) visit := by
  refine visitStable _ _ ?_ h
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact fun _ => rfl
  · refine Fin.cases ?_ (fun _ _ => rfl) l
    exact fun ne => (ne rfl).elim

end

theorem changeRead (ρ : Fin 8 → M) (Z k x y t : M)
    (no : ¬ sat (ext Z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext Z ρ))))) (reading readAt)) :
    sat (ext t (ext nilName (ext x (ext k (ext Z ρ))))) (reading readAt) := by
  simp only [reading,sat_and,sat,sat_lift] at h ⊢
  refine ⟨fun tag => visitInput _ k x y t _ (h.1 tag),?_⟩
  exact fun hn => (no (readRecord ρ Z k x y t (h.2 hn))).elim

theorem shiftRead (ρ : Fin 8 → M) (Z k x y : M)
    (no : ¬ sat (ext Z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext Z ρ)))) source.query.read) :
    sat (ext nilName (ext x (ext k (ext Z ρ)))) source.query.read := by
  rw [I.Query.read,sat_inst] at h ⊢
  let time := val (ext y (ext x (ext k (ext Z ρ)))) source.query.answer
  change sat (ext time (ext y (ext x (ext k (ext Z ρ)))))
    (.and source.query.inRange.lift (reading readAt)) at h
  change sat (ext time (ext nilName (ext x (ext k (ext Z ρ)))))
    (.and source.query.inRange.lift (reading readAt))
  rw [sat_and,sat_lift] at h ⊢
  refine ⟨?_,changeRead ρ Z k x y time no h.2⟩
  have ok := h.1
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (Internal.skip (Internal.skip source.range))) at ok ⊢
  rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip,
    source.range_spec] at ok ⊢
  obtain ⟨hx,p,hp,_⟩ := ok
  exact ⟨hx,p,hp,number_below (ext nilName (ext p ρ)) (.var 0) (.var 1) (num 0) rfl⟩

theorem outsideMove (ρ : Fin 8 → M) (y z : M)
    (no : ¬ sat (ext z ρ) q.record) (h : sat (ext y (ext z ρ)) outside) :
    sat (ext nilName (ext z ρ)) outside := by
  rw [outside,G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  intro hn
  apply shiftRead ρ z _ _ y no
  apply h
  intro a
  obtain ⟨u,v,_,hz,ltv⟩ := (numeric_spec ρ y z).mp a
  exact hn ((numeric_spec ρ nilName z).mpr
    ⟨num 0,v,rfl,hz,lt_of_le_of_lt (zero_le u) ltv⟩)

theorem outsideEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext nilName ρ)) outside := by
  rw [outside,G.UnitPA.Data.edge,sat,sat,source.apply_args]
  intro h
  have hn : ¬ sat (ext y (ext nilName ρ)) numeric := by
    intro e
    obtain ⟨u,v,_,eq,hu⟩ := (numeric_spec ρ y nilName).mp e
    rw [← (pair_inj eq).2] at hu
    exact not_lt_zero u hu
  have a := source.answer_domain ρ _ _ y nilName (h hn)
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ y nilName).mp a
  obtain ⟨c,w,e⟩ := (positive_spec ..).mp hp
  have b := (pair_inj e).1
  exact not_lt_zero _ (lt_of_lt_of_le (pair_pos _ _) (show le _ (num 0) from .inr b.symm))

theorem cutMove (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) cut) :
    sat (ext nilName (ext z ρ)) cut := by
  rw [cut,sat_ex] at h ⊢
  obtain ⟨p,hp⟩ := h
  rw [sat_and,I.sat_skip] at hp
  refine ⟨p,?_⟩
  rw [sat_and,I.sat_skip]
  refine ⟨hp.1,?_⟩
  rw [sat_sub,sat_sub]
  exact number_below _ _ _ (num 0) rfl

theorem edgeMove (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) edge) :
    sat (ext nilName (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  exact ⟨fun hr => ⟨cutMove ρ y z (h.1 hr).1,(h.1 hr).2⟩,
    fun no => outsideMove ρ y z no (h.2 no)⟩

theorem edgeEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext nilName ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift]
  exact fun h => outsideEmpty ρ y (h.2 (nilNotRecord ρ))

#print axioms edgeEmpty
#print axioms edgeMove
end LTF.F.Live.Names

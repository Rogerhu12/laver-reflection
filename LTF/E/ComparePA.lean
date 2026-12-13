import LTF.E.QueryInputs
import LTF.E.Arrival
import LTF.E.CheckedAction

/-! Eliminate an actual visit from the projection. The existential
direction builds the visit at this very time. The other direction
applies to every row and path that pass the visit test. -/
namespace LTF.E.Coded.PAQuery

open LTF.A.Model
open Laver.Arith (Form Term Proof Context)
open LTF.D.Internal.Supply (slots trial5)
open LTF.I

set_option maxRecDepth 4096

variable {R : Type} [Ops R] [IsPA R] {n : Nat}

theorem Scope.window {d : Data R} {l k x y : R} (h : Scope d l k x y) :
    lt (num 149) (answerM k) ∧ le (answerM k) l := by
  have hk : lt (num 149) k := lt_of_lt_of_le (num_lt.mpr (by decide)) h.lo
  refine ⟨lt_of_lt_of_le (lt_trans hk (lt_succ_self _))
    (le_trans (le_add_right _ _) (le_add_right _ _)),?_⟩
  exact le_trans (add_le_add_left (le_of_lt (num_lt.mpr (by decide : 2 < 3))) _)
    (le_trans (le_add_right _ _) h.hi)

private theorem fromVisit (ρ : Fin n → R) (s H M B O PO c U P w x y : Term n)
    (L : ActionLaws (val ρ s) (val ρ M))
    (hp : lt (val ρ P) (pow (num 2) (val ρ s)))
    {h t b : R} (hy : ValidM h t (val ρ y)) (hb : BelowM (val ρ y) b)
    (hc : lt b (val ρ c)) (v : sat ρ (visitF s H M B O PO c U w)) :
    sat ρ (projected s M P w x y) ↔
      Moves (val ρ s) (val ρ M) (val ρ P) (val ρ x) (val ρ y) := by
  rw [visitF,sat_and,visitRowF,sat_and,sat_and,sat_fixes] at v
  rw [sat_projected]
  exact projected_iff L hp v.1.1 v.1.2.1 hy hb hc

def columnAt (d : Data R) (i u : R) := Digit (pow d.s (S d.H)) d.X i u

private theorem sat_seen (σ : Fin 33 → R) (ok : sat σ slots.checked)
    {k : R} (ρ : Fin n → R) (d : Data (Term n)) (O PO c U x y : Term n)
    (ed : d.map (val ρ) = input σ)
    (h : Scope (input σ) (S (val σ slots.count)) k (val ρ x) (val ρ y))
    (eO : columnAt (input σ) (num 3) (val ρ O))
    (eP : columnAt (input σ) (num 4) (val ρ PO))
    (ec : HeadM (input σ).s (input σ).H (input σ).X (num 2) (val ρ c))
    (eU : columnAt (input σ) (answerM k) (val ρ U)) :
    sat ρ (seen d.s d.H d.M d.B O PO c U d.P x y) ↔
    Moves (input σ).s (input σ).M (input σ).P (val ρ x) (val ρ y) := by
  have es : val ρ d.s = (input σ).s := congrArg Data.s ed
  have eh : val ρ d.H = (input σ).H := congrArg Data.H ed
  have em : val ρ d.M = (input σ).M := congrArg Data.M ed
  have eb : val ρ d.B = (input σ).B := congrArg Data.B ed
  have ep : val ρ d.P = (input σ).P := congrArg Data.P ed
  let L := (table_of_check σ slots ok).table.laws
  obtain ⟨hj,jl⟩ := h.window
  have hc := le_of_lt (lt_of_lt_of_le (lt_trans (num_lt.mpr (by decide : 2 < 149)) hj) jl)
  obtain ⟨v,p,hv,hp,hc'⟩ := trial_heads σ slots ok hc
  obtain ⟨m,hm,_,_,_,hy⟩ := h.range
  have cut : lt m (val ρ c) := by
    rw [hm.unique hv,ec.unique hp]
    exact hc'
  obtain ⟨_,_,_,_,_,vy⟩ := h.low
  have vis := Arrival.arrival σ slots ok L hj jl ρ d.s d.H d.M d.B O PO c U es eh em eb
    (by rw [es,eh]; exact eO) (by rw [es,eh]; exact eP)
    (by rw [es,eh]; exact ec) (by rw [es,eh]; exact eU)
  have aux (w : R) := @fromVisit R _ _ (n+1) (ext w ρ)
    d.s.lift d.H.lift d.M.lift d.B.lift O.lift PO.lift c.lift U.lift d.P.lift
    (.var 0) x.lift y.lift
  simp only [val_lift,es,em,ep] at aux
  have prod (w : R) := aux w L (row_bound σ slots ok) vy hy cut
  rw [seen,sat_ex]
  constructor
  · rintro ⟨w,g⟩
    obtain ⟨u,v⟩ := (sat_and ..).mp g
    exact (prod w u).mp v
  · intro g
    obtain ⟨w,u⟩ := vis
    exact ⟨w,(sat_and ..).mpr ⟨u,(prod w u).mpr g⟩⟩

private theorem eval_up (ρ : Fin n → R) (z : R) (d : Data (Term n)) :
    d.up.map (val (ext z ρ)) = d.map (val ρ) := by
  simp only [Data.up,Data.map,val_lift]

private theorem sat_at (ρ : Fin n → R) (d : Data (Term n)) (i : Term n) (p : Form (n+1)) :
    sat ρ (colAt d i p) ↔
      ∃ u, columnAt (d.map (val ρ)) (val ρ i) u ∧ sat (ext u ρ) p := sat_col ..

private theorem sat_top (ρ : Fin n → R) (d : Data (Term n)) (i : Term n) (p : Form (n+1)) :
    sat ρ (headAt d i p) ↔
      ∃ u, HeadM (d.map (val ρ)).s (d.map (val ρ)).H (d.map (val ρ)).X (val ρ i) u ∧
        sat (ext u ρ) p := sat_head ..

theorem sat_member (σ : Fin 33 → R) (ok : sat σ slots.checked)
    {k : R} (ρ : Fin n → R) (d : Data (Term n)) (J x y : Term n)
    (ed : d.map (val ρ) = input σ) (ej : val ρ J = answerM k)
    (h : Scope (input σ) (S (val σ slots.count)) k (val ρ x) (val ρ y)) :
    sat ρ (membership d J x y) ↔
      Moves (input σ).s (input σ).M (input σ).P (val ρ x) (val ρ y) := by
  have step (O PO c U : R) :=
    sat_seen σ ok (k := k) (ext U (ext c (ext PO (ext O ρ)))) d.up.up.up.up
      (.var 3) (.var 2) (.var 1) (.var 0) x.lift.lift.lift.lift y.lift.lift.lift.lift
      (by rw [eval_up,eval_up,eval_up,eval_up,ed])
  simp only [val_lift,val] at step
  simp only [membership,sat_and,sat_range,sat_at,sat_top,eval_up,ed,val_lift,val,ej]
  constructor
  · rintro ⟨_,O,ho,p,hp,c,hc,U,hu,g⟩
    exact (step O p c U h ho hp hc hu).mp g
  · intro g
    obtain ⟨hj,jl⟩ := h.window
    have fit (i : Nat) (hi : i < 149) := le_of_lt
      (lt_of_lt_of_le (lt_trans (num_lt.mpr hi) hj) jl)
    obtain ⟨_,O,ho,_⟩ := trial_head σ slots ok (fit 3 (by decide))
    obtain ⟨_,p,hp,_⟩ := trial_head σ slots ok (fit 4 (by decide))
    obtain ⟨c,hc⟩ := trial_head σ slots ok (fit 2 (by decide))
    obtain ⟨_,U,hu,_⟩ := trial_head σ slots ok jl
    exact ⟨h.range,O,ho,p,hp,c,hc,U,hu,(step O p c U h ho hp hc hu).mpr g⟩

private def test : Form 12 := compareAt.inst (Laver.Arith.next (.var 2))

private theorem boundMove (ρ : Fin 8 → R) (d : Data R) (k x y i : R) :
    sat (bind d (ext i (env ρ (descriptor d) k x y)))
      (movesF (fields 13).s (fields 13).M (fields 13).P (.var 10) (.var 9)) ↔
    Moves d.s d.M d.P x y :=
  sat_moves _ _ _ _ _ _

private theorem boundMember (σ : Fin 33 → R) (hσ : sat σ slots.checked)
    (ρ : Fin 8 → R) (k x y : R)
    (q : Scope (input σ) (S (val σ slots.count)) k x y) :
    sat (bind (input σ) (ext (answerM k) (env ρ (descriptor (input σ)) k x y)))
      (membership (fields 13) (.var 8) (.var 10) (.var 9)) ↔
    Moves (input σ).s (input σ).M (input σ).P x y :=
  sat_member σ hσ (k := k)
    (bind (input σ) (ext (answerM k) (env ρ (descriptor (input σ)) k x y)))
    (fields 13) (.var 8) (.var 10) (.var 9) rfl rfl q

private theorem compareModel (σ : Fin 33 → R) (hσ : sat σ slots.checked)
    (ρ : Fin 8 → R) (r : ρ 3 = pack (input σ)) (k x y : R)
    (q : Scope (input σ) (S (val σ slots.count)) k x y) :
    let e := env ρ (descriptor (input σ)) k x y
    sat (ext (answerM k) e) readAt ↔ sat (ext (S k) e) compareAt :=
  ((usingFixed ρ r k x y (answerM k)
    (membership (fields 13) (.var 8) (.var 10) (.var 9))).trans
      (boundMember σ hσ ρ k x y q)).trans
    ((usingFixed ρ r k x y (S k)
      (movesF (fields 13).s (fields 13).M (fields 13).P (.var 10) (.var 9))).trans
        (boundMove ρ (input σ) k x y (S k))).symm

private theorem readTest (ρ : Fin 8 → R) (z k x y : R) :
    let e := env ρ z k x y
    sat e (.iff restriction.read test) ↔
      (sat (ext (answerM k) e) readAt ↔ sat (ext (S k) e) compareAt) := by
  dsimp only
  rw [sat_iff,Query.read,test,sat_inst,sat_inst]
  <;> rfl

theorem pairIff {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift) :
    Proof (restriction.ready Γ) (.iff restriction.read test) := by
  apply consequence
  intro M _ _ τ h
  obtain ⟨ρ,z,k,x,y,rfl⟩ := splitEnv τ
  obtain ⟨σ,hσ,r,rfl,q⟩ := inspect tr ρ z k x y (tailCtx h)
  exact (readTest ρ _ k x y).mpr (compareModel σ hσ ρ r k x y q)

theorem forwardOfTrial {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift) :
    restriction.Forward Γ := by
  have g : Proof (restriction.guard :: restriction.ready Γ) test :=
    (Proof.here restriction.guard _).snd
  apply Proof.negI (q := restriction.read)
  · exact (((pairIff tr).snd.more _).mp g).more _
  · exact .here _ _

theorem reverseOfTrial {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift) :
    restriction.Reverse Γ := by
  have g : Proof (restriction.read :: restriction.ready Γ) test :=
    ((pairIff tr).fst.more _).mp (.here _ _)
  apply Proof.negI (q := test)
  · exact g.more _
  · exact (Proof.here restriction.opposite _).snd

end LTF.E.Coded.PAQuery

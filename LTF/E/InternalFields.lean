import LTF.E.Selected
import LTF.A.ArithmeticNum

/-! The trial and the stored descriptor in arbitrary models of PA.
The tuple used by a lookup is recovered from the trial, so any number
of lookups in different contexts have the same parameters. -/
namespace LTF.E.Coded.PAQuery
open Laver.Arith (Form Term)
open LTF.D.Internal.Supply (hide trial trial5 slots)
open LTF.A.Model

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {n : Nat}

def pack (d : Data M) : M :=
  pair d.s (pair d.H (pair d.M (pair d.B (pair d.P (pair d.X
    (pair d.left (pair d.right (num 0))))))))

def descriptor (d : Data M) : M :=
  pair d.s (pair d.H (pair d.M (pair d.B (pair d.X
    (pair (num 3) (pair (num 4) (pair d.P (pair d.left
      (pair (num 1) (pair (num 2) (num 0)))))))))))

def bind (d : Data M) (ρ : Fin n → M) : Fin (n+8) → M :=
  ext d.right (ext d.left (ext d.X (ext d.P (ext d.B (ext d.M (ext d.H (ext d.s ρ)))))))

theorem sat_hide (ρ : Fin n → M) (p : Form (n+8)) :
    sat ρ (hide n 8 p) ↔ ∃ d : Data M, sat (bind d ρ) p := by
  simp only [hide, sat_ex]
  constructor
  · rintro ⟨s,H,N,B,P,X,a,b,h⟩
    exact ⟨⟨s,H,N,B,P,X,a,b⟩,h⟩
  · rintro ⟨d,h⟩
    exact ⟨d.s,d.H,d.M,d.B,d.P,d.X,d.left,d.right,h⟩

theorem val_up8 (ρ : Fin n → M) (d : Data M) (t : Term n) :
    val (bind d ρ) (up8 t) = val ρ t := by
  simp only [up8, bind, val_lift]

theorem sat_record (ρ : Fin 8 → M) (z : M) :
    sat (ext z ρ) record ↔ ∃ d : Data M, ρ 3 = pack d ∧ z = descriptor d := by
  simp only [record, onTriple, sat_sub, rawRecord, sat_hide]
  apply exists_congr
  intro d
  rw [Data.equations, sat_and]
  rfl

def dropEnv (n : Nat) : (k : Nat) → (Fin (n+k) → M) → Fin n → M
  | 0, ρ => ρ
  | k+1, ρ => dropEnv n k (fun i => ρ i.succ)

theorem openHidden (n k : Nat) (ρ : Fin n → M) (p : Form (n+k))
    (h : sat ρ (hide n k p)) : ∃ e, dropEnv n k e = ρ ∧ sat e p := by
  induction k with
  | zero => exact ⟨ρ,rfl,h⟩
  | succ k ih =>
    obtain ⟨e,rfl,hp⟩ := ih (.ex p) h
    obtain ⟨x,hx⟩ := (sat_ex ..).mp hp
    exact ⟨ext x e,rfl,hx⟩

def input (σ : Fin 33 → M) := (unpacked slots).map (val σ)

theorem openTrial (ρ : Fin 2 → M) (h : sat ρ trial) :
    ∃ σ, sat σ slots.checked ∧ ρ 0 = pack (input σ) ∧ ρ 1 = val σ slots.count := by
  obtain ⟨σ,rfl,hc⟩ := openHidden 2 31 ρ slots.checked h
  have eq := ((sat_and ..).mp ((sat_and ..).mp hc).1).1
  exact ⟨σ,hc,eq,rfl⟩

theorem openTrial8 (ρ : Fin 8 → M) (h : sat ρ trial5.lift.lift.lift) :
    ∃ σ, sat σ slots.checked ∧ ρ 3 = pack (input σ) ∧ ρ 4 = val σ slots.count := by
  let τ := ext (ρ 3) (ext (ρ 4) Fin.elim0)
  have hp : sat τ trial := by
    simp only [Form.lift,trial5,D.Internal.Supply.trial4,D.Internal.Supply.trial3,
      D.Internal.Supply.pad,sat_sub] at h
    exact (show ∀ e : Fin 2 → M, sat e trial → e 0 = ρ 3 → e 1 = ρ 4 → sat τ trial from by
      intro e he h0 h1
      have ee : e = τ := by
        funext i
        match i with
        | 0 => exact h0
        | 1 => exact h1
      rwa [← ee]) _ h rfl rfl
  exact openTrial τ hp

variable [IsPA M]

private theorem pair_iff {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem pack_inj {d e : Data M} (h : pack d = pack e) : d = e := by
  cases d
  cases e
  simp only [pack, pair_iff] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩
  rfl

theorem fixed (ρ : Fin 8 → M) {d : Data M} (r : ρ 3 = pack d) (z : M) :
    sat (ext z ρ) record ↔ z = descriptor d := by
  rw [sat_record]
  constructor
  · rintro ⟨e,he,h⟩
    rwa [pack_inj (he.symm.trans r)] at h
  · exact fun h => ⟨d,r,h⟩

theorem sat_lookup (ρ : Fin n → M) (r : Term n) (p : Form (n+8))
    {d : Data M} (e : val ρ r = pack d) :
    sat ρ (lookup r p) ↔ sat (bind d ρ) p := by
  rw [lookup,sat_hide]
  simp only [sat_and,sat,val_up8,e]
  change (∃ a : Data M, pack d = pack a ∧ sat (bind a ρ) p) ↔ _
  constructor
  · rintro ⟨a,h,ha⟩
    rwa [pack_inj h]
  · exact fun h => ⟨d,rfl,h⟩

end LTF.E.Coded.PAQuery

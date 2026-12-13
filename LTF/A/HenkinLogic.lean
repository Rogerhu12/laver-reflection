import LTF.A.HenkinChain
import LTF.A.Numerals

namespace LTF.A.Model.Henkin
open Laver.Arith (Term Form Proof PA Peano)
open LTF.A.Outer (peano_sub)
variable {n : Nat} {p : Form 0} {ρ : Family n} {q r : Form n}

theorem exclusive (hp : ¬ PA p)
    (hq : EventuallyProved p ρ q) (hn : EventuallyProved p ρ (.neg q)) : False := by
  obtain ⟨k,hk⟩ := hq
  obtain ⟨l,hl⟩ := hn
  let i := max k l
  exact chain_cons hp i (Outer.Order.absurd (hk i (Nat.le_max_left _ _)) (hl i (Nat.le_max_right _ _)))

theorem neg_iff (hp : ¬ PA p) :
    EventuallyProved p ρ (.neg q) ↔ ¬ EventuallyProved p ρ q := by
  constructor
  · exact fun h f => exclusive hp f h
  · exact fun h => (decides p ρ q).resolve_left h

theorem imp_iff :
    EventuallyProved p ρ (.imp q r) ↔ (EventuallyProved p ρ q → EventuallyProved p ρ r) := by
  constructor
  · rintro ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨max k l,fun i hi => ?_⟩
    have f := hk i (by omega)
    dsimp only at f
    rw [Form.sub] at f
    exact .mp f (hl i (by omega))
  · intro h
    rcases decides p ρ q with hq | hn
    · obtain ⟨k,hk⟩ := h hq
      exact ⟨k,fun i hi => .intro ((hk i hi).more _)⟩
    · obtain ⟨k,hk⟩ := hn
      refine ⟨k,fun i hi => ?_⟩
      have g := hk i hi
      dsimp only at g
      rw [Form.sub] at g
      exact .intro (Outer.Order.absurd (.here _ _) (g.more _))

theorem all_iff (hp : ¬ PA p) {q : Form (n+1)} :
    EventuallyProved p ρ (.all q) ↔ ∀ x, EventuallyProved p (put x ρ) q := by
  refine ⟨prove_all,fun h => ?_⟩
  rcases universal_or_counter p ρ q with g | ⟨x,g⟩
  · exact g
  · exact False.elim (exclusive hp (h x) g)

theorem base_held (p : Form 0) (ρ : Family n) (h : Peano q) :
    EventuallyProved p ρ q := Ev.always (fun _ => .base (peano_sub h _))

theorem initial (p : Form 0) : EventuallyProved p Fin.elim0 p.neg := by
  have h : Steady (n:=0) Fin.elim0 0 := by
    intro i hi
    funext j
    exact Fin.elim0 j
  apply persists h
  have he : args (n:=0) Fin.elim0 0 = Outer.ids := by
    funext j
    exact Fin.elim0 j
  rw [he, Outer.form_id]
  exact .here _ _

end LTF.A.Model.Henkin

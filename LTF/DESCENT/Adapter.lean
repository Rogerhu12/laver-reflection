import LTF.DESCENT.Packed
import LTF.TOP3.Reading

/-! Use the same membership and the same quotient throughout the
TOP3 invariant calculation. The two auxiliary formulas here present
these relations for arithmetic induction only. They do not replace
the fixed H6 levels in the original sequent. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES
open LTF.DESCENT.Code
open LTF.DESCENT.Dial (State bind start up)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {n u a b p v : M}
open Laver.Arith

theorem presentation : ∃ a ρ, ∃ R : TOP3.Reading (M := M) a ρ w.mem,
    ∀ d x, R.link d x ↔ w.read d = x := by
  obtain ⟨c,equal⟩ := Packed.one w.equality
  obtain ⟨d,edge⟩ := Packed.one w.memDef
  let ρ : Fin 8 → M := ext c (ext d (fun _ => num 0))
  obtain ⟨s,hs⟩ := equal ρ (by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨0,rfl⟩)
  obtain ⟨p,hp⟩ := edge ρ (by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨1,rfl⟩)
  let all : Form 9 := .eq (.num 0) (.num 0)
  let a : I.Levels := ⟨all,all,s,p,s⟩
  have e : ∀ {u v x y}, w.read u = x → w.read v = y →
      (sat (ext u (ext v ρ)) a.sim ↔ x = y) := by
    rintro u v _ _ rfl rfl
    exact hs u v
  have m : ∀ {u v x y}, w.read u = x → w.read v = y →
      ((∃ b, sat (ext b (ext v ρ)) a.edge ∧ w.read b = x) ↔ w.mem x y) := by
    rintro u v _ _ rfl rfl
    constructor
    · rintro ⟨b,k,r⟩
      rw [← r]
      exact (hp _ _).mp k
    exact fun k => ⟨u,(hp _ _).mpr k,rfl⟩
  let R : TOP3.Reading a ρ w.mem := {
    link := fun u x => w.read u = x
    typed := fun u => ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
    onto := fun x => ⟨w.quote x,w.read_quote x⟩
    same := e
    mem := m }
  exact ⟨a,ρ,R,fun _ _ => Iff.rfl⟩

end LTF.DESCENT.World

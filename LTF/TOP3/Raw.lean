import LTF.H6.Adjacent
import LTF.G.Bisim
import LTF.H6.RankTest
import LTF.TOP3.Reading

/-! T3-R. A pairing obstruction in the raw relation of every fixed
adjacent level. Pairing on admissible points alone does not imply the
unrestricted row hypothesis used to form the ambient quotient. -/
namespace LTF.TOP3.BoundaryTest
open Laver.Arith LTF.A.Model LTF.H6 LTF.L1
variable {M : Type} [Ops M] [IsPA M] (t : Term 8) (ρ : Fin 8 → M)

theorem mixed {x y p : M}
    (out : ¬ Names.domain x (S (val ρ t))) (inside : Names.domain y (S (val ρ t)))
    (left : Rows.edge (adjacent t) ρ x p) (right : Rows.edge (adjacent t) ρ y p) :
    False := by
  have l := (Adjacent.edge t ρ x p).mp left
  have r := (Adjacent.edge t ρ y p).mp right
  by_cases ok : Names.domain p (S (val ρ t))
  · exact out (Names.initial ok (l.1 ok))
  · have eq : x = y := (l.2 ok).trans (r.2 ok).symm
    exact out (eq.symm ▸ inside)

theorem noRows : ¬ G.Rows (Rows.edge (adjacent t) ρ) := by
  intro h
  let s := S (val ρ t)
  let x := Names.boundary s
  let y := Names.boundary (val ρ t)
  have out : ¬ Names.domain x s := by
    intro d
    have cycle : lt s s := Names.bound_iff.mp d
    exact lt_asymm cycle cycle
  have inside : Names.domain y s := Names.bound_dom (lt_succ_self _)
  obtain ⟨p,e⟩ := h.two x y
  exact mixed t ρ out inside ((e x).mpr (.inl rfl)) ((e y).mpr (.inr rfl))

theorem noLevel : ¬ G.Level (Rows.edge (adjacent t) ρ) :=
  fun L => noRows t ρ L.toRows

private theorem noParent {h : M} (u : Obj (S h))
    (e : Names.mem (Names.boundary h) u.val)
    (all : ∀ k, Names.mem (Names.ord (num 0) k) u.val) : False := by
  rcases Names.inspect u.property with ⟨i,k,a,_⟩|⟨j,a,b⟩|⟨s,a,_,_⟩|⟨j,a,b⟩
  · rw [a] at e
    obtain ⟨_,_,bad,_⟩ := Names.mem_ord.mp e
    exact Names.bound_ne_ord bad
  · rw [a] at e
    exact not_lt_of_le (lt_succ.mp b) (Names.bound_iff.mp (Names.mem_bound.mp e))
  · have d := FiniteGraph.finite_lt (w := u) (y := Omega.numeral (S h) u.val)
      (.inr ⟨s,a⟩) (all u.val)
    exact lt_asymm d (snd_lt_pair _ _)
  · rw [a] at e
    exact not_lt_of_le (lt_succ.mp b) (Names.bound_iff.mp (Names.mem_graph.mp e).1)

variable {α : Type} {r : α → α → Prop} (R : Reading (adjacent t) ρ r)

private theorem direct {d b : M} {x y : α} (left : R.link d x) (right : R.link b y) :
    r x y ↔ Names.mem d b := by
  rw [← R.mem left right]
  have typ := (Adjacent.high t ρ b).mp ((R.typed b).mpr ⟨y,right⟩)
  have eq := (Adjacent.edge t ρ d b).trans (Adjacent.typed typ)
  constructor
  · rintro ⟨w,e,g⟩
    have same : w = d := (Adjacent.sim t ρ w d).mp ((R.same g left).mpr rfl)
    rw [same] at e
    exact eq.mp e
  · exact fun e => ⟨d,eq.mpr e,left⟩

/-- Even after restricting the carrier to the represented upper points
and allowing any quotient names, the top boundary has no closed cover.
This does not say that pairing of represented objects fails. -/
theorem noClosure {x : α} (link : R.link (Names.boundary (val ρ t)) x) :
    ¬ ∃ u, r x u ∧ G.Closed r u := by
  let h := val ρ t
  rintro ⟨u,edge,closed⟩
  obtain ⟨b,code⟩ := R.onto u
  have hb := (Adjacent.high t ρ b).mp ((R.typed b).mpr ⟨u,code⟩)
  apply noParent (h := h) ⟨b,hb⟩ ((direct (t := t) (ρ := ρ) (R := R) link code).mp edge)
  intro k
  have hk := (Adjacent.high t ρ (Names.ord (num 0) k)).mpr
    (Names.finite_dom _ _)
  obtain ⟨y,name⟩ := (R.typed _).mp hk
  apply (direct (t := t) (ρ := ρ) (R := R) name code).mp
  exact closed _ edge _ ((direct (t := t) (ρ := ρ) (R := R) name link).mpr
    (Names.mem_bound.mpr (Names.finite_dom _ _)))

theorem noCover (R : Reading (adjacent t) ρ r) : ¬ G.Rows r := by
  intro rows
  have hx := (Adjacent.high t ρ (Names.boundary (val ρ t))).mpr
    (Names.bound_dom (lt_succ_self _))
  obtain ⟨x,link⟩ := (R.typed _).mp hx
  exact noClosure (t := t) (ρ := ρ) (R := R) link (rows.cover x)

#print axioms noClosure
#print axioms noCover
#print axioms mixed
#print axioms noRows
#print axioms noLevel
end LTF.TOP3.BoundaryTest

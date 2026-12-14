import LTF.TOP3.Critical

/-! The critical test in the actual set language, at arbitrary slots.
The final graph entry is covered by mapsTo even when K is zero. -/
namespace LTF.TOP3.Critical
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
open LTF.H6.FiniteGraph (holds_maps holds_firstMoved holds_iterateAt)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

theorem holds_closed (x : Fin m) :
    Holds r θ (transitive x).body ↔ G.Closed r (θ x) := by
  change Holds r θ (univ (arr (mem (fresh m) (u x))
    (univ (arr (mem (fresh (m+1)) (u (fresh m)))
      (mem (fresh (m+1)) (u₂ x)))))).body ↔ _
  simp only [holds_univ,holds_arr,holds_mem,u₂,read_new,read_old,G.Closed]

theorem holds_ordinal (x : Fin m) :
    Holds r θ (ordinal x).body ↔ Ordinal r (θ x) := by
  change Holds r θ (conj (transitive x)
    (conj (univ (arr (mem (fresh m) (u x)) (transitive (fresh m))))
      (univ (univ (arr
        (conj (mem (u (fresh m)) (u₂ x)) (mem (fresh (m+1)) (u₂ x)))
        (disj (atMost (u (fresh m)) (fresh (m+1)))
          (mem (fresh (m+1)) (u (fresh m))))))))).body ↔ _
  simp only [holds_conj,holds_closed,holds_univ,holds_arr,holds_mem,holds_disj,
    holds_atMost,AtMost,u₂,read_new,read_old,Ordinal]

theorem holds_first (e l a : Fin m) :
    Holds r θ (firstMoved e l a).body ↔ First r (θ l) (θ e) (θ a) := by
  rw [holds_firstMoved,holds_ordinal]
  rfl

theorem holds_step (f e i : Fin m) :
    Holds r θ (iterateAt f e i).body ↔ Step r (θ f) (θ e) (θ i) :=
  holds_iterateAt f e i

def Sem (r : α → α → Prop) (K l e : α) :=
  ∃ D f z a, Witness r K l e D f z a

theorem holds_critical (e l k : Fin m) :
    Holds r θ (critical e l k).body ↔ Sem r (θ k) (θ l) (θ e) := by
  let D := u (fresh m)
  let f := fresh (m+1)
  let z := u (fresh (m+2))
  let a := fresh (m+3)
  let i := fresh (m+2)
  change Holds r θ (existsF (existsF
    (conj (successor (u₂ k) D) (conj (mapsTo f D (u₂ l)) (conj
      (existsF (existsF (conj (numeral 0 z)
        (conj (entry (u₂ f) z a) (firstMoved (u₄ e) (u₄ l) a)))))
      (univ (arr (mem i (u₃ k)) (iterateAt (u f) (u₃ e) i)))))))).body ↔ _
  simp only [holds_ex,holds_conj,holds_successor,holds_maps,holds_numeral,
    holds_entry,holds_first,holds_univ,holds_arr,holds_mem,holds_step,
    D,f,z,a,i,u₄,u₃,u₂,read_old,read_new]
  constructor
  · rintro ⟨d,g,sd,mg,⟨o,b,hz,hb,hfirst⟩,steps⟩
    exact ⟨d,g,o,b,sd,mg,hz,hb,hfirst,steps⟩
  · rintro ⟨d,g,o,b,h⟩
    exact ⟨d,g,h.succ,h.graph,⟨o,b,h.zero,h.start,h.first⟩,h.steps⟩

#print axioms holds_critical
end LTF.TOP3.Critical

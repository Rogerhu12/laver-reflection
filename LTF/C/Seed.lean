import LTF.C.Layers
import LTF.C.Transfer

namespace LTF.C.World.Witness

variable {U : Type} {W : World U} {a b : U} {f : U → U} {u : Nat → U}
  {m k : Nat}

/-- Every cut above a moved ordinal meets the critical sequence. If it
were closed under f it would contain its own upper bound. -/
theorem cuts (w : W.Witness m a b f u) (B : W.Basic) (i : Nat) (hi : i ≤ m) :
    W.Cuts (u i) f := by
  intro x hx mx d hd xd
  have oi := (w.limit B i hi).1
  have od : W.IsOrd d := hd.elim (W.ord_mem oi) (fun e => e.symm ▸ oi)
  have init : W.mem (u 0) d := by
    rcases W.tri (w.limit B 0 (by omega)).1 (W.ord_mem oi hx) with h|h|h
    · exact W.trans od h xd
    · exact h.symm ▸ xd
    · rw [w.fixed _ h] at mx
      exact (W.irr x mx).elim
  apply Classical.byContradiction
  intro hn
  have run : ∀ j, j ≤ i → W.mem (u j) d := by
    intro j
    induction j with
    | zero => exact fun _ => init
    | succ j ih =>
      intro hj
      rw [w.steps j (by omega)]
      exact Classical.byContradiction fun bad => hn ⟨_,ih (by omega),bad⟩
  have final := run i (Nat.le_refl _)
  rcases hd with h|h
  · exact W.asymm h final
  · exact W.irr _ (h ▸ final)

theorem seed (w : W.Witness (k+2) a b f u) (B : W.Basic) :
    W.Cuts (u (k+1)) f ∧ ∀ i, i ≤ k → W.mem (u i) (u (k+1)) :=
  ⟨w.cuts B _ (by omega), fun _ hi => w.strict B (by omega) (by omega)⟩

end LTF.C.World.Witness

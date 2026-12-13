import LTF.C.Basic
import LTF.C.Local

/-!
The first-order cut condition is equivalent to finite escape for elementary
maps.  Iterates after the first one outside the source are irrelevant.
The selected diagonal point works on the trace alone.
-/
namespace LTF.C.World
variable {U : Type} {W : World U} {a b γ c d : U} {f : U → U} {R : Rel U}

def follow (f : U → U) (x : U) : Nat → U
  | 0 => x
  | n+1 => f (follow f x n)

theorem Emb.cuts_iff (e : W.Emb a b f) : W.Cuts a f ↔
    ∀ x, W.mem x a → W.mem x (f x) → ∃ n, ¬ W.mem (follow f x n) a := by
  classical
  constructor
  · intro h x hx hm
    apply Classical.byContradiction
    intro bad
    have ha (n : Nat) : W.mem (follow f x n) a :=
      Classical.byContradiction fun hn => bad ⟨n,hn⟩
    let d := W.sep a fun y => ∃ n, W.mem y (follow f x n)
    have md (y : U) : W.mem y d ↔ ∃ n, W.mem y (follow f x n) := by
      apply (W.mem_sep ..).trans
      exact ⟨And.right, fun ⟨n,k⟩ => ⟨W.trans e.lo.1 k (ha n), n, k⟩⟩
    have da : W.sub d a := fun {_} hh => ((W.mem_sep ..).mp hh).1
    have od : W.IsOrd d := by
      refine ⟨?_,fun y hy => e.lo.1.2 y (da hy)⟩
      intro y hy z hz
      obtain ⟨n,hn⟩ := (md y).mp hy
      exact (md z).mpr ⟨n, W.trans (W.ord_mem e.lo.1 (ha n)) hz hn⟩
    obtain ⟨y,hy,ny⟩ := h x hx hm d (W.ord_le od e.lo.1 da) ((md _).mpr ⟨1,hm⟩)
    obtain ⟨n,hn⟩ := (md y).mp hy
    exact ny ((md _).mpr ⟨n+1,e.mono hn (ha n)⟩)
  · intro h x hx hm d hd xd
    obtain ⟨n,hn⟩ := h x hx hm
    apply Classical.byContradiction
    intro bad
    have closed (y) (hy : W.mem y d) : W.mem (f y) d :=
      Classical.byContradiction fun h' => bad ⟨y,hy,h'⟩
    have stay (i) : W.mem (follow f x i) d := by
      induction i with
      | zero => exact xd
      | succ i ih => exact closed _ ih
    exact hn (hd.elim (fun k => e.lo.1.1 k (stay n)) (fun k => k ▸ stay n))

theorem Crit.unique (o : W.IsOrd γ) (h : W.Crit γ R c) (k : W.Crit γ R d) : c = d := by
  rcases W.tri (W.ord_mem o h.1) (W.ord_mem o k.1) with lt|e|gt
  · exact (k.2.2 _ lt h.2.1).elim
  · exact e
  · exact (h.2.2 _ gt k.2.1).elim

theorem crit_ex (o : W.IsOrd γ) (hc : W.mem c γ) (h : R c c) : ∃ d, W.Crit γ R d := by
  classical
  induction c using W.wf.induction with
  | h c ih =>
    by_cases q : ∃ z, W.mem z c ∧ R z z
    · obtain ⟨z,hz,r⟩ := q
      exact ih z hz (W.trans o hz hc) r
    · exact ⟨c, hc, h, fun z hz r => q ⟨z,hz,r⟩⟩

noncomputable def point (W : World U) (γ : U) (R : Rel U) : U := by
  classical
  exact if h : ∃ c, W.Crit γ R c then h.choose else γ

theorem point_eq (o : W.IsOrd γ) (h : W.Crit γ R c) : W.point γ R = c := by
  have ex : ∃ z, W.Crit γ R z := ⟨c,h⟩
  rw [point,dite_eq_left ex]
  exact Crit.unique o ex.choose_spec h

theorem point_spec (o : W.IsOrd γ) (h : W.point γ R ≠ γ) : W.Crit γ R (W.point γ R) := by
  classical
  by_cases ex : ∃ z, W.Crit γ R z
  · obtain ⟨z,hz⟩ := ex
    rw [point_eq o hz]
    exact hz
  · exact (h (by rw [point,dite_eq_right ex])).elim

theorem point_top (_o : W.IsOrd γ) (h : ∀ z, W.mem z γ → ¬ R z z) : W.point γ R = γ := by
  have n : ¬ ∃ z, W.Crit γ R z := fun ⟨z,hz⟩ => h z hz.1 hz.2.1
  rw [point, dite_eq_right n]

theorem point_top_iff (o : W.IsOrd γ) :
    W.point γ R = γ ↔ ∀ z, W.mem z γ → ¬ R z z := by
  refine ⟨?_, point_top o⟩
  intro h z hz p
  obtain ⟨d,k⟩ := crit_ex o hz p
  have e := (point_eq o k).symm.trans h
  exact W.irr _ (e ▸ k.1)

end LTF.C.World

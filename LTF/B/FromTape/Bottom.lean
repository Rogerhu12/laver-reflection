import LTF.B.FromTape.Translate
import LTF.B.FromTape.Body

/-! The two translations can differ even on a block ending in bottom.
Convert a source proof for this entire family without comparing guards.
The number of binders is arbitrary in the PA model. -/
namespace LTF.B.FromTape.Bottom
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Source (equal member negS impS allS exS andS)
open Laver.Arith (Proof)
open LTF.I.Direct
variable {M : Type} [Ops M] {x a b q y : M}

def bot : M := A.Model.node 10 (num 0) (num 0)
def Ends (u : M) := ∃ k, u = pair k bot
def Refuted (q : M) := Formed q → Prov (negS q)

private def Good (r : M) :=
  (∀ d f, r = H.pack 1 [d,bot,f] → Refuted f) ∧
  (∀ d k f, r = H.pack 2 [d,pair k bot,f] → Refuted f)

private theorem good_def : Definable (Good (M := M)) := by
  have wp := Syntax.formed_def (M := M)
  have pp := prov_def (M := M)
  have dr : Definable (Refuted (M := M)) := by
    unfold Definable Refuted
    exact dp_imp (app₁ wp (dt_var 0))
      (app₁ pp (dPair (dt_const (num 2)) (dPair (dt_var 0) (dt_const (num 0)))))
  unfold Definable Good
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 2)
        (dPair (dt_const (num 1)) (dPair (dt_var 1)
          (dPair (dt_const (bot : M)) (dPair (dt_var 0) (dt_const (num 0))))))
    · exact app₁ dr (dt_var 0)
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 3)
        (dPair (dt_const (num 2)) (dPair (dt_var 2)
          (dPair (dPair (dt_var 1) (dt_const (bot : M)))
            (dPair (dt_var 0) (dt_const (num 0))))))
    · exact app₁ dr (dt_var 0)

variable [IsPA M]

private theorem pair_eq {i j k t : M} : pair i j = pair k t ↔ i = k ∧ j = t :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem inner (w : Formed (negS a)) : Formed a := by
  simpa [Syntax.Shape,Source.IsAtom,equal,member,impS,negS,allS,H.pack,
    pair_eq,num_inj] using Syntax.unfolded w

theorem body (w : Formed (allS x a)) : Formed a := by
  simpa [Syntax.Shape,Source.IsAtom,equal,member,impS,negS,allS,H.pack,
    pair_eq,num_inj,and_assoc] using Syntax.unfolded w

private theorem double (w : Formed a) (p : Prov a) : Prov (negS (negS a)) :=
  (Local.mp (Local.dni w) (Local.leaf w p)).closed

theorem base (x : M) : Refuted (negS (allS x (equal x x))) := by
  intro _
  have h := Syntax.eqF x x
  exact double (Syntax.all x h) (Prov.gen x (Prov.ax (Logical.reflRule x) h) h)

theorem step (x a : M) (r : Refuted b) : Refuted (exS x (andS a b)) := by
  intro w
  have e : Formed (negS (andS a b)) := body (inner w)
  have f : Formed (impS a (negS b)) := inner (inner e)
  have ⟨fa,fn⟩ := children f
  have g : Prov (impS a (negS b)) :=
    (Local.mp (Local.k fn fa) (Local.leaf fn (r (inner fn)))).closed
  exact double (Syntax.all x e) (Prov.gen x (double f g) e)

private theorem matrix {R : H.Prior M} {d f : M}
    (s : Translate.MatRow R d bot f) : Refuted f := by
  rcases s with ⟨_,rfl⟩|⟨u,v,g,l,h⟩
  · exact base _
  · simp [bot,A.Model.node,pair_eq,num_inj] at h

private theorem advance (R : H.Prior M) (r : M) (st : Translate.Step R r)
    (ih : ∀ k xs, R k xs → Good (H.pack k xs)) : Good r := by
  constructor
  · rintro d f rfl
    exact matrix st.matrix
  · rintro d k f rfl
    obtain ⟨j,p,e,h⟩ := st.block
    obtain ⟨rfl,rfl⟩ := pair_inj e
    rcases h with ⟨_,hp⟩ | ⟨i,g,_,hg,rfl⟩
    · exact (ih _ _ hp).1 d f rfl
    · exact step d (Translate.Graph.natZ d (S d)) ((ih _ _ hg).2 _ _ _ rfl)

theorem refute (ρ : Fin 5 → M) (h : sat ρ independent.translate) (e : Ends (ρ 1)) :
    Refuted (ρ 0) := by
  obtain ⟨B,c,l,ok,root⟩ := Translate.read ρ h
  obtain ⟨k,eq⟩ := e
  exact (ok.induct good_def advance root).2 _ k _ (by rw [eq])

theorem convert (ρ : Fin 5 → M) (tr : sat ρ independent.translate)
    (e : Ends (ρ 1)) (hw : Formed (ρ 0)) (hy : Formed y) : Link (ρ 0) y := by
  have r := refute ρ tr e hw
  exact (Local.discharge hw (Local.explode hw hy (.leaf (Syntax.neg hw) r) (.hyp hw))).closed

end LTF.B.FromTape.Bottom

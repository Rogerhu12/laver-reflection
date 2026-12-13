import LTF.A.Coherent
import LTF.A.DefTerm

/-! # Agreement on available entries

An arbitrary closed table can contain extra marks. On every entry available
in an accurate table at the same cutoff it must give the same truth bit.
The induction is on internal formula codes and varies the assignment. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] {D s u t r p a y v : M}

private def MatchAt (D s u t r p : M) : Prop :=
  lt p D → ∀ a, lt a D → mark s p a → mark t p a ∧ (mark r p a ↔ mark u p a)

private theorem match_def (D s u t r : M) : Definable (MatchAt D s u t r) := by
  unfold Definable MatchAt
  repeat' first
    | apply dp_mark | apply dp_lt | apply dt_var | apply dt_const
    | apply dp_imp | apply dp_all | apply dp_and | apply dp_iff

variable [IsPA M]

private theorem match_ready (g : MatchAt D s u t r y) (hy : lt y D)
    (q : Ready D s a y v) : Ready D t a y v ∧
    ∀ i, lt i v → (mark r y (pair i a) ↔ mark u y (pair i a)) := by
  have both := fun i hi => g hy _ (q i hi).1 (q i hi).2
  exact ⟨fun i hi => ⟨(q i hi).1,(both i hi).1⟩,
    fun i hi => (both i (lt_succ.mpr (.inl hi))).2⟩

private theorem match_step (acc : Accurate D D s u) (cl : A.Model.Closed D t r)
    (p : M) (ih : ∀ d, lt d p → MatchAt D s u t r d) : MatchAt D s u t r p := by
  intro hp a ha hs
  have rules := (cl a ha).2
  rcases (acc p a hp hp ha).1.mp hs with
    ⟨rfl,_⟩ | ⟨x,y,rfl,v,w,hx,hy,_⟩ | ⟨x,y,rfl,v,w,hx,hy,_⟩ |
    ⟨x,y,rfl,hx,hy,_⟩ | ⟨x,y,rfl,hx,hy,_⟩ |
    ⟨x,y,rfl,v,hx,q,_⟩ | ⟨x,y,rfl,v,hx,q,_⟩
  · obtain ⟨m,e⟩ := (cl a ha).1 hp
    exact ⟨m,e.trans ((acc.closed a ha).1 hp).2.symm⟩
  · obtain ⟨m,e⟩ := ((rules x hx.1 y hy.1).1 v w hx hy).1 hp
    exact ⟨m,e.trans ((acc.atomic ha v w hx hy).1 hp).2.symm⟩
  · obtain ⟨m,e⟩ := ((rules x hx.1 y hy.1).1 v w hx hy).2 hp
    exact ⟨m,e.trans ((acc.atomic ha v w hx hy).2 hp).2.symm⟩
  · have lx := lt_trans (node_left ..) hp
    have ly := lt_trans (node_right ..) hp
    obtain ⟨mx,ex⟩ := ih x (node_left ..) lx a ha hx
    obtain ⟨my,ey⟩ := ih y (node_right ..) ly a ha hy
    obtain ⟨m,e⟩ := ((rules x lx y ly).2.1 mx my).1 hp
    rw [ex,ey] at e
    exact ⟨m,e.trans ((acc.binary ha hx hy).1 hp).2.symm⟩
  · have lx := lt_trans (node_left ..) hp
    have ly := lt_trans (node_right ..) hp
    obtain ⟨mx,ex⟩ := ih x (node_left ..) lx a ha hx
    obtain ⟨my,ey⟩ := ih y (node_right ..) ly a ha hy
    obtain ⟨m,e⟩ := ((rules x lx y ly).2.1 mx my).2 hp
    rw [ex,ey] at e
    exact ⟨m,e.trans ((acc.binary ha hx hy).2 hp).2.symm⟩
  · have ly := lt_trans (node_right ..) hp
    obtain ⟨ready,eq⟩ := match_ready (ih y (node_right ..)) ly q
    obtain ⟨m,e⟩ := ((rules x hx.1 y ly).2.2 v hx ready).1 hp
    refine ⟨m,e.trans (Iff.trans ?_ ((acc.binder ha v hx q).1 hp).2.symm)⟩
    exact forall_congr' fun i => imp_congr_ctx Iff.rfl (eq i)
  · have ly := lt_trans (node_right ..) hp
    obtain ⟨ready,eq⟩ := match_ready (ih y (node_right ..)) ly q
    obtain ⟨m,e⟩ := ((rules x hx.1 y ly).2.2 v hx ready).2 hp
    refine ⟨m,e.trans (Iff.trans ?_ ((acc.binder ha v hx q).2 hp).2.symm)⟩
    exact exists_congr fun i => and_congr_right (eq i)

theorem agree (acc : Accurate D D s u) (cl : A.Model.Closed D t r)
    (hp : lt p D) (ha : lt a D) (hs : mark s p a) :
    mark t p a ∧ (mark r p a ↔ mark u p a) :=
  strong_induction_on p (match_def D s u t r) (match_step acc cl) hp a ha hs

end LTF.H

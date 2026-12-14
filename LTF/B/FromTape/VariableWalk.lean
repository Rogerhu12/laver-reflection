import LTF.B.FromTape.Walk
import LTF.B.FromTape.Variable

/-! A variable changes at exactly its own level. After that step its
new name is above both result slots, so all remaining environment
extensions leave it unchanged. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal impS negS andS)
open Change (Result)
open Translate.Graph (natZ)
open LTF.B.FromTape.Syntax (Formed)
open Fresh (Shift)
open Translate (high)
variable {M : Type} [Ops M] {x y z t u v a b i l d j C : M}

def Guarded (C r : M) := ∃ k, lt (num 7) r ∧ lt (S (S (S k))) r ∧ Implies C (natZ r k)

private def Phase (z y l i D a b : M) := Formed D ∧
  (¬ lt z i → ¬ lt y i →
  (¬ lt l i ∧ a = equal z l ∧ b = equal (high l) (high y)) ∨
  (lt l i ∧ ∃ r, lt z r ∧ lt (high y) r ∧ a = equal z r ∧ b = equal r (high y) ∧ Guarded D r))

private theorem phase_def (z y l : M) : Definable₄ (Phase z y l) := by
  have wi := LTF.B.FromTape.derives_def (M := M)
  have wf := Syntax.formed_def (M := M)
  unfold Definable₄ Phase Guarded high equal H.pack
  simp only [List.foldr]
  unfold S
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dtNat
    | apply dt_pair
    | apply dt_add
    | apply app₂ wi
    | apply app₁ wf
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_ex

variable [IsPA M]

private theorem atomBounds (p : Shift i t (equal x y) a) : lt x t ∧ lt y t := by
  have h := p.view.1
  exact ⟨lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h,
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h⟩

private theorem image (p : Shift i t (equal x y) a)
    (hx : Source.Change i t x u) (hy : Source.Change i t y v) : a = equal u v :=
  Result.eqF hx hy _ p

private theorem higher (h : lt i y) : lt (high i) (high y) := by
  unfold high
  rw [add_comm i,add_comm y]
  exact add_lt_add_left h _

private theorem hit (i t : M) : Source.Change i t i t := .inl ⟨rfl,rfl⟩

private theorem kept (t : M) (e : lt i x) : Source.Change i t x x :=
  .inr ⟨fun g => lt_irrefl i (g ▸ e),rfl⟩

private theorem projections {a b : M} (wa : Formed a) (wb : Formed b) :
    Implies (andS a b) a ∧ Implies (andS a b) b := by
  have w := Syntax.conj wa wb
  have wn := Syntax.neg wb
  have p : Local [andS a b] (andS a b) := .hyp w
  constructor
  · have t : Local [negS a,andS a b] (impS a (negS b)) :=
      Local.discharge wa (Local.explode wa wn (.weak _ (.hyp (Syntax.neg wa))) (.hyp wa))
    exact ⟨w,wa,(Local.discharge w (Local.indirect wa t (.weak _ p))).closed⟩
  · have t : Local [negS b,andS a b] (impS a (negS b)) := Local.discharge wa (.weak _ (.hyp wn))
    exact ⟨w,wb,(Local.discharge w (Local.indirect wb t (.weak _ p))).closed⟩

theorem Guarded.localized (p : Guarded C t) : Implies C (Natural.localized t) := by
  obtain ⟨k,lo,hi,h⟩ := p
  exact h.trans (LTF.B.FromTape.Change.compareGuard lo hi).1

private theorem advance {D k : M} (h : Phase z y l i D a b)
    (small : lt (num 7) t) (bound : lt (S (S (S k))) t)
    (p : Shift i t a u) (q : Shift (high i) t b v) : Phase z y l (S i) (andS D (natZ t k)) u v := by
  have w := (LTF.B.FromTape.Change.compareGuard small bound).1.1
  have hh := projections h.1 w
  refine ⟨Syntax.conj h.1 w,?_⟩
  intro hz hy
  have iz : lt i z := Classical.byContradiction fun n => hz (lt_succ.mpr (le_of_not_lt n))
  have iy : lt i y := Classical.byContradiction fun n => hy (lt_succ.mpr (le_of_not_lt n))
  have wz : ¬ lt z i := fun e => lt_irrefl _ (lt_trans e iz)
  have wy : ¬ lt y i := fun e => lt_irrefl _ (lt_trans e iy)
  rcases h.2 wz wy with ⟨hl,rfl,rfl⟩|⟨hl,r,rz,ry,rfl,rfl,j,sj,bj,pj⟩
  · rcases lt_trichotomy i l with il|rfl|li
    · refine .inl ⟨?_,image p (kept t iz) (kept t il),
        image q (kept t (higher il)) (kept t (higher iy))⟩
      intro h'
      rcases lt_succ.mp h' with e|e
      · exact hl e
      · rw [e] at il
        exact lt_irrefl _ il
    · exact .inr ⟨lt_succ_self _,t,(atomBounds p).1,(atomBounds q).2,
        image p (kept t iz) (hit _ t),image q (hit _ t) (kept t (higher iy)),
        k,small,bound,hh.2⟩
    · exact (hl li).elim
  · exact .inr ⟨lt_trans hl (lt_succ_self _),r,rz,ry,
      image p (kept t iz) (kept t (lt_trans iz rz)),
      image q (kept t (lt_trans (higher iy) ry)) (kept t (higher iy)),j,sj,bj,hh.1.trans pj⟩

theorem variableImages (room : Paired.Room d z j y) (hl : lt l d)
    (h : Run d (equal z l) (equal (high l) (high y)) C a b) :
    ∃ r, lt z r ∧ lt (high y) r ∧ a = equal z r ∧ b = equal r (high y) ∧ Guarded C r := by
  have init : Phase z y l (num 0) initial (equal z l) (equal (high l) (high y)) :=
    ⟨Syntax.all _ (Syntax.eqF _ _),fun _ _ => .inl ⟨not_lt_zero _,rfl,rfl⟩⟩
  have endAt := Run.fold (phase_def z y l) init
    (fun _ _ _ _ _ _ _ _ prev _ small _ bound p q => advance prev small bound p q) h
  rcases endAt.2 room.1 room.2.1 with pre|post
  · exact (pre.1 hl).elim
  · exact post.2

theorem variableView (room : Paired.Room d z j y) (hl : lt l d)
    (h : Run d (equal z l) (equal (high l) (high y)) C a b)
    (p : Shift z t a u) (q : Shift (high y) t b v) :
    MatrixEnv.Bi C u v := by
  obtain ⟨r,rz,ry,rfl,rfl,_⟩ := variableImages room hl h
  rw [image p (hit z t) (kept t rz),image q (kept t ry) (hit _ t)]
  exact Paired.variableAt h.context t r

#check variableView
#print axioms variableView
end LTF.B.FromTape.Witness.Walk

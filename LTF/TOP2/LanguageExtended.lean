import LTF.TOP2.LanguageScan

/-!
# The diagonal, an exceptional pair, and the remaining similarity test

The certified reader supplies the literal diagonal separation axiom.
It also selects all names of any one requested ordered pair, even
when many different names code that pair. For the extended matrix
the exact remaining condition is one similarity row per level,
independent of the three parameters of the matrix.
-/
namespace LTF.TOP2.Scan
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.D.Internal.Supply (trial5)
open LTF.B.Fm (Holds setAt)
open TagLevel (Level reader)
open Quotient.RawCut (diagonal extended)

variable (f : Form 10) {M : Type} [Ops M] (ρ : Fin 8 → M)

def SimilarityRows :=
  ∀ k : M, ∃ s : Node f ρ, ∀ z : Node f ρ, Level (TagCut.prior f reader ρ) k z.val →
    (R f ρ z s ↔ G.Scan (R f ρ) (G.Sim (R f ρ)) z)

variable [IsPA M] (tr : sat ρ trial5.lift.lift.lift)
  (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include tr hp pos in
theorem equality (t : Node f ρ) :
    G.Slice (R f ρ) (G.Scan (R f ρ) (G.Trim (R f ρ) t Eq)) := by
  have d : Definable₂ (@Eq M) := dp_eq (dt_var 0) (dt_var 1)
  exact slice f ρ tr p hp pos t Eq d (fun _ _ => ⟨Subtype.ext,congrArg Subtype.val⟩)
    (num 0) (fun _ _ _ _ _ _ eq => eq)

include tr hp pos in
theorem diagonalValid :
    B.Valid (R f ρ) (B.ZAx.sep diagonal.body).form := by
  apply Quotient.rawValidOfSlices diagonal.body
  intro θ b
  obtain ⟨c,row⟩ := equality f ρ tr p hp pos (θ 1) b
  exact ⟨c,fun x => (row x).trans (and_congr Iff.rfl
    (Quotient.RawCut.holds_diagonal (r := R f ρ) (θ := setAt θ 0 x)).symm)⟩

private theorem sameName (d : M) (x a u : Node f ρ) (small : lt u.val d)
    (h : Like f ρ (Probes.bound d) x a) : x = u ↔ a = u := by
  have hit := (Probes.observed f reader (Q f reflexive) ρ d x.val a.val u.val small h).1
  exact ⟨fun e => Subtype.ext (hit.mp (congrArg Subtype.val e)),
    fun e => Subtype.ext (hit.mpr (congrArg Subtype.val e))⟩

include tr hp pos in
/-- This slice contains every code of the requested exceptional pair
inside the two bounds. It makes no assumption about similarity. -/
theorem singleton (t u v : Node f ρ) :
    G.Slice (R f ρ) (G.Scan (R f ρ) (G.Trim (R f ρ) t (fun x y => x = u ∧ y = v))) := by
  let d := add (S u.val) (S v.val)
  have left : lt u.val d := lt_of_lt_of_le (lt_succ_self _) (le_add_right _ _)
  have right : lt v.val d := lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)
  have test : Definable₂ (fun x y => x = u.val ∧ y = v.val) :=
    dp_and (dp_eq (dt_var 0) (dt_const u.val)) (dp_eq (dt_var 1) (dt_const v.val))
  refine slice f ρ tr p hp pos t _ test ?_ (Probes.bound d) ?_
  · exact fun _ _ => and_congr ⟨Subtype.ext,congrArg Subtype.val⟩
      ⟨Subtype.ext,congrArg Subtype.val⟩
  · exact fun x y a b l r _ =>
      and_congr (sameName f ρ d x a u left l) (sameName f ρ d y b v right r)

include tr hp pos in
private theorem anyPair (t : Node f ρ) :
    G.Slice (R f ρ) (G.Scan (R f ρ) (G.Trim (R f ρ) t (fun _ _ => True))) := by
  have yes : Definable₂ (fun (_ _ : M) => True) := by
    have eq : (fun (_ _ : M) => True) = (fun x _ => x = x) :=
      funext fun _ => funext fun _ => propext ⟨fun _ => rfl,fun _ => trivial⟩
    rw [eq]
    exact dp_eq (dt_var 0) (dt_var 0)
  exact slice f ρ tr p hp pos t _ yes (fun _ _ => Iff.rfl)
    (num 0) (fun _ _ _ _ _ _ _ => Iff.rfl)

include tr hp pos in
private theorem column (s : Node f ρ) : G.Slice (R f ρ) (fun z => R f ρ z s) := by
  let P := Q f reflexive
  have desc : Definable (fun z => TagAdmit.edge f P ρ z s.val) :=
    app₂ (LabelProfiles.binary (TagAdmit.edgeForm f P) ρ) (dt_var 0) (dt_const s.val)
  obtain ⟨d,stable⟩ := Probes.support f reader P ρ tr s.val (TagAdmit.prior f P ρ s.property)
  exact select f ρ tr p hp pos _ desc (fun _ => Iff.rfl) d
    (fun x y h => (stable x.val y.val h).mp)

private theorem combine {α : Type} (r : α → α → Prop) (t u v b s z : α)
    (h : r z b → (r z s ↔ G.Scan r (G.Sim r) z)) :
    (((r z b ∧ r z s) ∧ G.Scan r (G.Trim r t (fun _ _ => True)) z) ∨
      (r z b ∧ G.Scan r (G.Trim r t (fun x y => x = u ∧ y = v)) z)) ↔
      r z b ∧ G.Scan r (G.Trim r t (G.Extra r u v)) z := by
  constructor
  · rintro (⟨⟨e,a⟩,x,y,⟨xt,yt,_⟩,op⟩|⟨e,x,y,⟨xt,yt,special⟩,op⟩)
    · obtain ⟨i,j,sim,op'⟩ := (h e).mp a
      obtain ⟨rfl,rfl⟩ := G.op_unique op' op
      exact ⟨e,_,_,⟨xt,yt,.inl sim⟩,op⟩
    · exact ⟨e,x,y,⟨xt,yt,.inr special⟩,op⟩
  · rintro ⟨e,x,y,⟨xt,yt,sim|special⟩,op⟩
    · exact .inl ⟨⟨e,(h e).mpr ⟨x,y,sim,op⟩⟩,x,y,⟨xt,yt,trivial⟩,op⟩
    · exact .inr ⟨e,x,y,⟨xt,yt,special⟩,op⟩

include tr hp pos in
theorem extra (known : SimilarityRows f ρ) (t u v : Node f ρ) :
    G.Slice (R f ρ) (G.Scan (R f ρ) (G.Trim (R f ρ) t (G.Extra (R f ρ) u v))) := by
  let P := Q f reflexive
  intro b
  obtain ⟨s,sim⟩ := known b.val
  obtain ⟨c,hc⟩ := column f ρ tr p hp pos s b
  obtain ⟨d,hd⟩ := anyPair f ρ tr p hp pos t c
  obtain ⟨e,he⟩ := singleton f ρ tr p hp pos t u v b
  obtain ⟨a,ha⟩ := (TagAdmit.rows f P ρ tr p hp pos).join d e
  refine ⟨a,fun z => (ha z).trans ?_⟩
  have low (hit : R f ρ z b) : Level (TagCut.prior f reader ρ) b.val z.val :=
    TagLevel.down f (Probes.test f reader P) ρ tr (x := z.val)
      (TagAdmit.prior f P ρ b.property) (TagLevel.atSelf _ b.val) hit
  exact (or_congr ((hd z).trans (and_congr (hc z) Iff.rfl)) (he z)).trans
    (combine (R f ρ) t u v b s z (fun h => sim z (low h)))

private theorem onlySimilarity {α : Type} (r : α → α → Prop) (t z : α)
    (closed : G.Closed r t) (off : ¬ r t t) (hit : r z t) :
    G.Scan r (G.Trim r t (G.Extra r t t)) z ↔ G.Scan r (G.Sim r) z := by
  constructor
  · rintro ⟨x,y,⟨xt,_,sim|⟨eq,_⟩⟩,op⟩
    · exact ⟨x,y,sim,op⟩
    · exact (off (eq ▸ xt)).elim
  · rintro ⟨x,y,sim,op⟩
    have both : r x t ∧ r y t := by
      obtain ⟨u,v,_,row,top⟩ := op
      have e := closed z hit v ((top v).mpr (.inr rfl))
      exact ⟨closed v e x ((row x).mpr (.inl rfl)),closed v e y ((row y).mpr (.inr rfl))⟩
    exact ⟨x,y,⟨both.1,both.2,.inl sim⟩,op⟩

include tr hp pos in
theorem extended_iff :
    B.Valid (R f ρ) (B.ZAx.sep extended.body).form ↔ SimilarityRows f ρ := by
  let P := Q f reflexive
  constructor
  · intro valid k
    obtain ⟨t,layer⟩ := TagAdmit.layer f P ρ p hp pos k
    have closed : G.Closed (R f ρ) t := by
      intro y hy z e
      exact (layer z).mpr (TagLevel.down f (Probes.test f reader P) ρ tr (x := z.val)
        (TagAdmit.prior f P ρ y.property) ((layer y).mp hy) e)
    have off : ¬ R f ρ t t := by
      intro loop
      obtain ⟨c,row⟩ := (TagAdmit.rows f P ρ tr p hp pos).two t t
      have here := (row t).mpr (.inl rfl)
      refine TagAdmit.well f P ρ tr p hp t ⟨c,here,fun z hz => ?_⟩
      have eq : z = t := ((row z).mp hz).elim id id
      subst z
      exact ⟨t,here,loop⟩
    obtain ⟨s,row⟩ := separate (p := extended.body) valid (fun _ => t) t
    refine ⟨s,fun z hz => (row z).trans ?_⟩
    have hit := (layer z).mpr hz
    refine (and_iff_right hit).trans ?_
    exact ((Quotient.RawCut.holds_extended (r := R f ρ) (θ := setAt (fun _ => t) 0 z)).trans
        (onlySimilarity (R f ρ) t z closed off hit))
  · intro known
    apply Quotient.rawValidOfSlices extended.body
    intro θ b
    obtain ⟨c,row⟩ := extra f ρ tr p hp pos known (θ 1) (θ 2) (θ 3) b
    exact ⟨c,fun z => (row z).trans (and_congr Iff.rfl
      (Quotient.RawCut.holds_extended (r := R f ρ) (θ := setAt θ 0 z)).symm)⟩

#print axioms equality
#print axioms diagonalValid
#print axioms singleton
#print axioms extra
#print axioms extended_iff
end LTF.TOP2.Scan

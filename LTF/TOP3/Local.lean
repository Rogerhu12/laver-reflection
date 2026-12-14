import LTF.TOP3.Segments

/-!
# Following one ordinal cut through the rank stage

This version only asks for an ordinal cut at the initial level. To advance,
take its actual image under e. The transported formula identifies the
image as an ordinal cut on the next level. The subset clause of T10 puts
that image back in the source whenever another step is required.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.H6.FiniteGraph (Maps)
open LTF.B.ArithGraph (Entry)
open LTF.TOP3.Critical
open LTF.TOP3.Separator (Cut Across)
variable {α : Type} {r : α → α → Prop} {l V W e : α}

theorem underStage {X A : α} (H : H6.Rank.Stage r l V)
    (small : r X V) (sub : ∀ z, r z A → r z X) : r A V := by
  obtain ⟨D,f,_,_,last,rule⟩ := H
  obtain ⟨j,B,jl,h,into⟩ := (rule l V last X).mp small
  exact (rule l V last A).mpr ⟨j,B,jl,h,fun z hz => into z (sub z hz)⟩

theorem stageClosed (H : H6.Rank.Stage r l V) (cl : G.Closed r l) : G.Closed r V := by
  obtain ⟨D,f,_,_,last,rule⟩ := H
  intro X small z zx
  obtain ⟨j,B,jl,h,into⟩ := (rule l V last X).mp small
  obtain ⟨k,C,kj,g,sub⟩ := (rule j B h z).mp (into z zx)
  exact (rule l V last z).mpr ⟨k,C,cl j jl k kj,g,sub⟩

theorem domainAt {x y : α} (g : Maps r e V W) (d : Entry r e x y) : r x V := by
  obtain ⟨p,a,b⟩ := d
  obtain ⟨z,c,below,t⟩ := g.1.1 p a
  have eq : x = z := (G.op_unique (r := r) (p := p)
    (x := x) (y := y) (a := z) (b := c) b t).1
  exact eq.symm ▸ below

variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {R : Reading a ρ r} {h m : M} {K : α} {Y : M → α}

theorem detectOrdinal (R : Reading a ρ r) :
    ∃ p : M → Prop, Definable p ∧ ∀ {d i}, R.link d i → (p d ↔ G.Ordinal r i) := by
  apply unary (P := G.Ordinal r)
  exact quoted (B.EmbeddingFormula.ordinal 0) (F := fun i _ _ => G.Ordinal r i)
    (fun i j k => (holds_ordinal (m := 3) (θ := triple i j k) 0).trans (Separator.ordinal_eq _))
    (Name.slot R 0) (Name.slot R 0) (Name.slot R 0)

variable [IsPA M]

theorem freshLast (t : R.History h m K) : ¬ r K K := by
  let P := fun i => G.Closed r i ∧ ¬ r i i
  have d : R.Shown (n := 1) (fun θ => P (θ 0)) :=
    Shown.both (Shown.closed (Name.slot R 0))
      (Shown.denies (Shown.member (Name.slot R 0) (Name.slot R 0)))
  suffices P K from this.2
  refine R.inductHistory t (unary (P := P) d) ?_ ?_
  · intro z hz
    exact ⟨fun b hb => (hz b hb).elim,hz z⟩
  · rintro i j ⟨cl,ir⟩ s
    constructor
    · intro x hx y hy
      rcases (s x).mp hx with hit|eq
      · exact (s y).mpr (Or.inl (cl _ hit _ hy))
      · subst x
        exact (s y).mpr (Or.inl hy)
    · intro bad
      have ij := (s i).mpr (Or.inr rfl)
      rcases (s j).mp bad with hit|eq
      · exact ir (cl _ hit _ ij)
      · exact ir (eq ▸ ij)

def cuts (R : Reading a ρ r) (h m : M) (V : α) (Y : M → α) (i x : α) : Prop :=
  r x V ∧ G.Ordinal r x ∧ ∃ j, le j m ∧ R.Cell h j i ∧ (r x (Y j) ∨ Cut r (Y j) x)

theorem Indexed.cuts (D : R.Indexed m Y) (h : M) (V : α) :
    R.Detect (R.cuts h m V Y) := by
  obtain ⟨q,dq,level⟩ := D
  obtain ⟨p,dp,read⟩ := R.detectCut
  obtain ⟨o,do',ord⟩ := R.detectOrdinal
  obtain ⟨a',da,mem⟩ := R.detectMem
  obtain ⟨u,du,same⟩ := R.detectEq
  obtain ⟨v,vh⟩ := R.onto V
  let U := fun b => sat (ext b ρ) a.upper
  have dt : Definable U := upperDef
  have dh := gets_def h
  refine ⟨fun b c => a' c v ∧ o c ∧ ∃ j d w, le j m ∧
    Gets h j d ∧ U d ∧ u d b ∧ U w ∧ q j w ∧ (a' c w ∨ p w c),?_,?_⟩
  · unfold le
    definable
  · intro b c i x bi cx
    constructor
    · rintro ⟨small,z,j,d,w,jm,g,k,s,t,f,test⟩
      obtain ⟨y,dy⟩ := (R.typed _).mp k
      obtain ⟨Z,wz⟩ := (R.typed _).mp t
      have yi := (same dy bi).mp s
      have eq := (level j jm wz).mp f
      exact ⟨(mem cx vh).mp small,(ord cx).mp z,j,jm,⟨d,g,yi ▸ dy⟩,
        eq ▸ (or_congr (mem cx wz) (read wz cx)).mp test⟩
    · rintro ⟨small,z,j,jm,⟨d,g,di⟩,test⟩
      obtain ⟨w,wy⟩ := R.onto (Y j)
      exact ⟨(mem cx vh).mpr small,(ord cx).mpr z,j,d,w,jm,g,
        (R.typed d).mpr ⟨i,di⟩,(same di bi).mpr rfl,(R.typed w).mpr ⟨_,wy⟩,
        (level j jm wy).mpr rfl,(or_congr (mem cx wy) (read wy cx)).mpr test⟩

/-- The point left at the last index need not be mapped again.
The first image is nevertheless used even at length zero. -/
theorem localAction (t : R.History h m K) (D : R.Indexed m Y)
    (put : Adjoin r) (extensional : ∀ x y, (∀ z, r z x ↔ r z y) → x = y)
    (stage : H6.Rank.Stage r l V) (cl : G.Closed r l) (tgt : G.Closed r W)
    (low : ∀ x, r x V → G.Ordinal r x → r x l)
    (maps : Maps r e V W) (go : Across r V W e)
    (shift : ∀ i, le i m → Entry r e (Y i) (Y (S i)))
    (inside : ∀ x b y c, r x V → r b V → Entry r e x y → Entry r e b c →
      r x b → G.Ordinal r x → r y c ∧ G.Ordinal r y)
    {u x : α} (cut : Cut r (Y (num 0)) u) (ord : G.Ordinal r u)
    (first : First r l e x) (before : r x u ∨ x = u) :
    R.Action K l e := by
  have src := stageClosed stage cl
  have yin (i) (hi : le i m) := domainAt maps (shift i hi)
  have uv := underStage stage (yin _ (zero_le _)) (fun z h => ((cut z).mp h).1)
  have initial : r x V ∧ G.Ordinal r x ∧ (r x (Y (num 0)) ∨ Cut r (Y (num 0)) x) := by
    rcases before with g|eq
    · have h := (cut x).mp g
      exact ⟨src _ uv _ g,h.2,.inl h.1⟩
    · subst x
      exact ⟨uv,ord,.inr cut⟩
  refine ⟨put,x,R.cuts h m V Y,D.cuts h V,first,?_,?_⟩
  · intro z empty
    obtain ⟨a,cell,ha⟩ := t.first
    have eq := extensional a z (fun x =>
      ⟨fun f => (ha x f).elim,fun f => (empty x f).elim⟩)
    exact ⟨initial.1,initial.2.1,num 0,zero_le m,eq ▸ cell,initial.2.2⟩
  · rintro i below j s w0 ⟨xv,xo,k,small,cell,stored⟩
    have km : lt k m := by
      rcases small with g|eq
      · exact g
      · subst k
        exact (freshLast t ((R.cellUnique cell t.last) ▸ below)).elim
    obtain ⟨v,w,vb,wb,ss⟩ := t.next k km
    have eq := R.cellUnique vb cell
    subst v
    have same := extensional w j (fun z => (ss z).trans (s z).symm)
    obtain ⟨y,xy,_⟩ := maps.1.2 w0 xv
    have next := yin _ (succ_le_of_lt km)
    have transport : r y V ∧ G.Ordinal r y ∧ (r y (Y (S k)) ∨ Cut r (Y (S k)) y) := by
      rcases stored with member|endpt
      · obtain ⟨hit,yo⟩ := inside _ _ _ _ xv (yin k small) xy (shift k small) member xo
        exact ⟨src _ next _ hit,yo,.inl hit⟩
      · obtain ⟨moved,yo⟩ := Separator.cutAcross src tgt go (yin k small) xv
          (maps.2 _ _ (shift k small)) (maps.2 _ _ xy) (shift k small) xy endpt xo
        exact ⟨underStage stage next (fun z hz => ((moved z).mp hz).1),yo,.inr moved⟩
    obtain ⟨yv,yo,moved⟩ := transport
    exact ⟨y,low y yv yo,xy,yv,yo,S k,succ_le_of_lt km,same ▸ wb,moved⟩

#print axioms localAction
end LTF.TOP3.Reading

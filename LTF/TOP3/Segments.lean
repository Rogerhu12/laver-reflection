import LTF.TOP3.Internal
import LTF.TOP3.Separator

/-!
# Internal critical values of a segment shift

Y is indexed by the arithmetic model itself. Only the map to ranks through
m+1 needs a definable graph on upper labels. Adjacent membership between
segments is propagated by PA induction. The orbit starts at the rank of Y 0
and uses exactly the restriction to the source at m+1.
-/
namespace LTF.TOP3.Reading
open LTF.A.Model
open LTF.B.ArithGraph (Entry)
open LTF.TOP3.Critical

variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} (R : Reading a ρ r) {h m n : M} {K l e : α}

/-- Recognition of rank values at arithmetic indices, only through n.
This is not an internal set of ordered pairs. -/
def Indexed (n : M) (u : M → α) : Prop :=
  ∃ p : M → M → Prop, Definable₂ p ∧ ∀ i, le i n →
    ∀ {d x}, R.link d x → (p i d ↔ x = u i)

theorem detectEq : R.Detect Eq :=
  detectOfShown (R := R) (P := Eq) (Shown.same (Name.slot R 0) (Name.slot R 1))

theorem detectMem : R.Detect r :=
  detectOfShown (R := R) (P := r) (Shown.member (Name.slot R 0) (Name.slot R 1))

theorem indexedOfCodes {n : M} {u : M → α} {p : M → M → Prop}
    (d : Definable₂ p)
    (select : ∀ i, le i n → (∃ b, p i b) ∧ ∀ b, p i b → R.link b (u i)) :
    R.Indexed n u := by
  obtain ⟨q,dq,read⟩ := R.detectEq
  refine ⟨fun i c => ∃ b, p i b ∧ q c b,?_,?_⟩
  · definable
  · intro i hi c x hx
    obtain ⟨⟨b,hb⟩,hit⟩ := select i hi
    constructor
    · rintro ⟨w,t,s⟩
      exact (read hx (hit _ t)).mp s
    · intro eq
      exact ⟨b,hb,(read hx (hit _ hb)).mpr eq⟩

theorem indexedOfList [IsPA M] {n : M} {u : M → α} {h : M}
    (read : ∀ i, le i n → R.Cell h i (u i)) : R.Indexed n u := by
  apply R.indexedOfCodes (gets_def h)
  intro i hi
  obtain ⟨c,g,t⟩ := read i hi
  refine ⟨⟨c,g⟩,fun b f => ?_⟩
  rwa [gets_unique f g]


variable {R} {u : M → α}

theorem detectCut (R : Reading a ρ r) : R.Detect (Separator.Cut r) := by
  apply detectOfShown
  exact quoted (Separator.formula 0 1) (F := fun y k _ => Separator.Cut r y k)
    (fun i j k => Separator.read (θ := triple i j k) 0 1)
    (Name.slot R 0) (Name.slot R 1) (Name.slot R 1)

theorem Indexed.rankOf {ω : α} {rank stage succ : α → α}
    (D : R.Indexed n u) (H : G.RankLaws r ω rank stage succ)
    (seg : ∀ i, le i n → G.Segment r ω rank stage succ (u i)) :
    R.Indexed n (fun i => rank (u i)) := by
  obtain ⟨q,dq,eval⟩ := D
  obtain ⟨p,dp,read⟩ := R.detectCut
  let U := fun b => sat (ext b ρ) a.upper
  have du : Definable U := upperDef
  refine ⟨fun i c => ∃ b, U b ∧ q i b ∧ p b c,?_,?_⟩
  · definable
  · intro i hi c x cx
    have trueCut : Separator.Cut r (u i) (rank (u i)) := ((seg i hi).identify H).1
    constructor
    · rintro ⟨b,t,v,f⟩
      obtain ⟨w,bw⟩ := (R.typed _).mp t
      have eq := (eval i hi bw).mp v
      have cut : Separator.Cut r (u i) x := eq ▸ (read bw cx).mp f
      exact H.ext _ _ (fun z => (cut z).trans (trueCut z).symm)
    · intro eq
      obtain ⟨b,w⟩ := R.onto (u i)
      exact ⟨b,(R.typed _).mpr ⟨_,w⟩,(eval i hi w).mpr rfl,
        (read w cx).mpr (eq.symm ▸ trueCut)⟩

theorem Indexed.rel (D : R.Indexed n u) :
    ∃ p : M → M → Prop, Definable₂ p ∧
      ∀ i j, le i n → le j n → (p i j ↔ r (u i) (u j)) := by
  obtain ⟨q,dq,eval⟩ := D
  obtain ⟨p,dp,read⟩ := R.detectMem
  let U := fun b => sat (ext b ρ) a.upper
  have du : Definable U := upperDef
  refine ⟨fun i j => ∃ b c, U b ∧ U c ∧ q i b ∧ q j c ∧ p b c,?_,?_⟩
  · definable
  · intro i j hi hj
    constructor
    · rintro ⟨b,c,t,w,x,y,v⟩
      obtain ⟨f,hf⟩ := (R.typed _).mp t
      obtain ⟨g,hg⟩ := (R.typed _).mp w
      rw [← (eval i hi hf).mp x,← (eval j hj hg).mp y]
      exact (read hf hg).mp v
    · intro t
      obtain ⟨b,hb⟩ := R.onto (u i)
      obtain ⟨c,hc⟩ := R.onto (u j)
      exact ⟨b,c,(R.typed b).mpr ⟨_,hb⟩,(R.typed c).mpr ⟨_,hc⟩,
        (eval i hi hb).mpr rfl,(eval j hj hc).mpr rfl,(read hb hc).mpr t⟩

variable [IsPA M]

theorem Indexed.chain (D : R.Indexed n u)
    (cls : ∀ i, le i n → G.Closed r (u i))
    (edge : ∀ i, lt i n → r (u i) (u (S i))) :
    ∀ i, lt i n → r (u i) (u n) := by
  obtain ⟨p,dp,read⟩ := D.rel
  let A := fun j => le j n → ∀ i, lt i j → p i j
  have da : Definable A := by
    unfold A le
    definable
  have first : A (num 0) := fun _ i h => (not_lt_zero i h).elim
  have step : ∀ j, A j → A (S j) := by
    intro j ih sj i hi
    have jn := lt_of_lt_of_le (lt_succ_self j) sj
    apply (read i (S j) (le_of_lt (lt_of_lt_of_le hi sj)) sj).mpr
    rcases lt_succ.mp hi with g|eq
    · have ip := ih (le_of_lt jn) i g
      have hit := (read i j (le_of_lt (lt_trans g jn)) (le_of_lt jn)).mp ip
      exact cls _ sj _ (edge _ jn) _ hit
    · subst i
      exact edge _ jn
  intro i hi
  exact (read i n (le_of_lt hi) (le_refl n)).mp
    (induction_on n da first step (le_refl n) i hi)

def bandAt (R : Reading a ρ r) (h m : M) (u : M → α) (x y : α) : Prop :=
  ∃ i, le i m ∧ R.Cell h i x ∧ y = u i

theorem Indexed.band (D : R.Indexed (S m) u) (h : M) :
    R.Detect (R.bandAt h m u) := by
  obtain ⟨q,dq,eval⟩ := D
  obtain ⟨p,dp,read⟩ := R.detectEq
  let U := fun b => sat (ext b ρ) a.upper
  have du : Definable U := upperDef
  have dh := gets_def h
  refine ⟨fun b c => ∃ i, le i m ∧ (∃ d, Gets h i d ∧ U d ∧ p d b) ∧ q i c,?_,?_⟩
  · unfold le
    definable
  · intro b c x y bx cy
    constructor
    · rintro ⟨i,k,⟨d,get,ok,eq⟩,rnk⟩
      obtain ⟨v,dv⟩ := (R.typed _).mp ok
      have e := (read dv bx).mp eq
      exact ⟨i,k,⟨d,get,e ▸ dv⟩,(eval i (le_of_lt (lt_succ.mpr k)) cy).mp rnk⟩
    · rintro ⟨i,k,⟨d,get,dx⟩,eq⟩
      exact ⟨i,k,⟨d,get,(R.typed d).mpr ⟨x,dx⟩,(read dx bx).mpr rfl⟩,
        (eval i (le_of_lt (lt_succ.mpr k)) cy).mpr eq⟩

theorem orbitAction (t : R.History h m K) (D : R.Indexed (S m) u)
    (put : Adjoin r) (extensional : ∀ x y, (∀ z, r z x ↔ r z y) → x = y)
    (ir : ¬ r K K) (first : First r l e (u (num 0)))
    (low : ∀ i, le i m → r (u i) l)
    (move : ∀ i, lt i m → Entry r e (u i) (u (S i))) : R.Action K l e := by
  refine ⟨put,u (num 0),R.bandAt h m u,D.band h,first,?_,?_⟩
  · intro z empty
    obtain ⟨a,cell,ha⟩ := t.first
    have eq := extensional a z (fun x =>
      ⟨fun f => (ha x f).elim,fun f => (empty x f).elim⟩)
    exact ⟨num 0,zero_le m,eq ▸ cell,rfl⟩
  · rintro i below j s x ⟨k,small,cell,rfl⟩
    have km : lt k m := by
      rcases small with g | eq
      · exact g
      · subst k
        exact (ir ((R.cellUnique cell t.last) ▸ below)).elim
    obtain ⟨v,w,vb,wb,ss⟩ := t.next k km
    have eq := R.cellUnique vb cell
    subst v
    have same := extensional w j (fun z => (ss z).trans (s z).symm)
    exact ⟨u (S k),low _ (succ_le_of_lt km),move k km,
      S k,succ_le_of_lt km,same ▸ wb,rfl⟩

variable {ω : α} {rank stage succ : α → α}

private theorem lowOfRank {x A : α} (D : G.Segment r ω rank stage succ A)
    (H : G.RankLaws r ω rank stage succ) (small : r (rank x) (rank A)) : r x A := by
  obtain ⟨low,ord⟩ := ((D.identify H).1 _).mp small
  have nxt := (D.succDef _ low ord).low D.tv
  have row := (D.stageDef _ nxt (H.ordSucc _ ord)).low D.tv
  exact D.closed _ row x ((H.mem _ (H.ordSucc _ ord) x).mpr (H.step _))

/-- All arithmetic indices, including m, use the same levels, map and e.
The shift at 0 is also used when m = 0, to verify that a0 is moved. -/
theorem segmentAction (t : R.History h m K) (put : Adjoin r)
    (H : G.RankLaws r ω rank stage succ) (Y : M → α)
    (D : R.Indexed (S m) (fun i => rank (Y i)))
    (seg : ∀ i, le i (S (S m)) → G.Segment r ω rank stage succ (Y i))
    (edge : ∀ i, le i (S m) → r (Y i) (Y (S i)))
    (shift : ∀ i, le i m → Entry r e (Y i) (Y (S i)))
    (fixed : ∀ x, r x (Y (num 0)) → Entry r e x x)
    (cross : Separator.Across r (Y (S m)) (Y (S (S m))) e)
    (maps : H6.FiniteGraph.Maps r e (Y (S m)) (Y (S (S m))))
    : R.Action K (rank (Y (S m))) e := by
  let u := fun i => rank (Y i)
  have src := seg (S m) (le_of_lt (lt_succ_self _))
  have tgt := seg (S (S m)) (le_refl _)
  have bot := seg (num 0) (zero_le _)
  have rise (i) (hi : lt i (S m)) : r (u i) (u (S i)) :=
    (seg (S i) (le_of_lt (succ_lt_succ hi))).rise H (edge i (le_of_lt hi))
  have small (i) (hi : le i m) : r (u i) (u (S m)) :=
    D.chain (fun _ _ => (H.ordRank _).1) rise i (lt_succ.mpr hi)
  have inside (i) (hi : le i m) : r (u i) (Y (S m)) :=
    (((src.identify H).1 _).mp (small i hi)).1
  have next (i) (hi : le i m) : Entry r e (u i) (u (S i)) := by
    have yin : r (Y i) (Y (S m)) := lowOfRank src H (small i hi)
    have prev := seg i (le_of_lt (lt_succ.mpr (le_of_lt (lt_succ.mpr hi))))
    have following := seg (S i) (le_of_lt (succ_lt_succ (lt_succ.mpr hi)))
    exact Separator.shiftRank H prev following src.closed tgt.closed cross maps
      yin (inside i hi) (shift i hi)
  refine orbitAction t D put H.ext (H.ir K) ?_ small
    (fun i hi => next i (le_of_lt hi))
  refine ⟨small _ (zero_le _),?_,?_,?_⟩
  · have ord := H.ordRank (Y (num 0))
    refine ⟨ord.1,ord.2.1,?_⟩
    rintro x y ⟨hx,hy⟩
    rcases ord.2.2 x y hx hy with eq|lo|gt
    · exact .inl (.inr eq)
    · exact .inl (.inl lo)
    · exact .inr gt
  · intro hit
    obtain ⟨b,_,uniq⟩ := maps.1.2 _ (inside _ (zero_le _))
    have eq : u (num 0) = u (S (num 0)) :=
      (uniq _ hit).symm.trans (uniq _ (next _ (zero_le _)))
    have less := rise (num 0) (lt_succ.mpr (zero_le _))
    exact H.ir (u (S (num 0))) (eq ▸ less)
  · intro b below
    have low := (((bot.identify H).1 _).mp below).1
    exact fixed b low

#print axioms Indexed.chain
#print axioms orbitAction
#print axioms segmentAction
end LTF.TOP3.Reading
